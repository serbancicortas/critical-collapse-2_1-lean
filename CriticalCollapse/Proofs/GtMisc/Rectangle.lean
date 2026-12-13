module

public import CriticalCollapse.Proofs.BpMon4.GT08
public import CriticalCollapse.Proofs.Ext.Gronwall

@[expose] public section
namespace CriticalCollapse.GtMisc
open Set DoubleNull

/--: the characteristic rectangle used by GT-22. -/
def rect (u₁ u₂ v₁ v₂ : ℝ) : Set (ℝ × ℝ) := Icc u₁ u₂ ×ˢ Icc v₁ v₂

/--: the left data edge of the rectangle. -/
def leftEdge (u₁ v₁ v₂ : ℝ) : Set (ℝ × ℝ) := {u₁} ×ˢ Icc v₁ v₂

/--: the bottom data edge of the rectangle. -/
def bottomEdge (u₁ u₂ v₁ : ℝ) : Set (ℝ × ℝ) := Icc u₁ u₂ ×ˢ {v₁}

/--: S is a past subset of the rectangle,
contains both data edges, and is contained in the development. -/
structure RectanglePast (D S : Set (ℝ × ℝ)) (u₁ u₂ v₁ v₂ : ℝ) : Prop where
  subset : S ⊆ rect u₁ u₂ v₁ v₂ ∩ D
  past : ∀ p ∈ S, ∀ q ∈ rect u₁ u₂ v₁ v₂,
    q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ S
  left : leftEdge u₁ v₁ v₂ ⊆ S
  bottom : bottomEdge u₁ u₂ v₁ ⊆ S

/-- Graph node GT-22#first-order-bounds:
each past point is joined to the left data edge by its horizontal segment. -/
theorem gt22_segmentU {D S : Set (ℝ × ℝ)} {u₁ u₂ v₁ v₂ : ℝ}
    (H : RectanglePast D S u₁ u₂ v₁ v₂) {p : ℝ × ℝ} (hp : p ∈ S) :
    ∀ t ∈ Icc u₁ p.1, (t,p.2) ∈ S := by
  intro t ht
  have hb := (H.subset hp).1
  exact H.past p hp (t,p.2) ⟨⟨ht.1,ht.2.trans hb.1.2⟩,hb.2⟩ ht.2 le_rfl

/-- Graph node GT-22#first-order-bounds:
each past point is joined to the bottom data edge by its vertical segment. -/
theorem gt22_segmentV {D S : Set (ℝ × ℝ)} {u₁ u₂ v₁ v₂ : ℝ}
    (H : RectanglePast D S u₁ u₂ v₁ v₂) {p : ℝ × ℝ} (hp : p ∈ S) :
    ∀ t ∈ Icc v₁ p.2, (p.1,t) ∈ S := by
  intro t ht
  have hb := (H.subset hp).1
  exact H.past p hp (p.1,t) ⟨hb.1,⟨ht.1,ht.2.trans hb.2.2⟩⟩ le_rfl ht.2

/-- Graph node GT-22#first-order-bounds:
incoming-radius negativity makes radius nonincreasing along horizontal segments. -/
theorem gt22_radius_le_left {k : ℕ} {Λ rIn u₁ u v : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    (hu : u₁ ≤ u) (hseg : ∀ t ∈ Icc u₁ u, (t,v) ∈ D) :
    r (u,v) ≤ r (u₁,v) := by
  have hsol := hdev.2.2.2.2.2.1
  have hr1 : ContDiffOn ℝ 1 r D := hsol.2.2.2.1.of_le (by norm_num)
  have hh := Energy2.integral_partialU_segment (a := u₁) (b := u) (V := v) hsol.2.1 hr1
    (by simpa only [uIcc_of_le hu] using hseg)
  have hi : (∫ t in u₁..u, partialU D r (t,v)) ≤ 0 := by
    have hn : 0 ≤ ∫ t in u₁..u, -partialU D r (t,v) := by
      apply intervalIntegral.integral_nonneg hu
      intro t ht
      exact neg_nonneg.mpr (BpMon4.gt08_duRadiusNegative hdev hΛ (hseg t ht)).le
    rw [intervalIntegral.integral_neg] at hn
    linarith
  rw [hh] at hi
  linarith

/-- Graph node GT-22#first-order-bounds:
the outgoing-radius derivative is nonincreasing along horizontal segments. -/
theorem gt22_dvRadius_le_left {k : ℕ} {Λ rIn u₁ u v : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    (hu : u₁ ≤ u) (hseg : ∀ t ∈ Icc u₁ u, (t,v) ∈ D) :
    partialV D r (u,v) ≤ partialV D r (u₁,v) := by
  have hsol := hdev.2.2.2.2.2.1
  have hr2 : ContDiffOn ℝ 2 r D := hsol.2.2.2.1.of_le (by
    have hk := hsol.1; norm_cast at hk ⊢; omega)
  have hdv : ContDiffOn ℝ 1 (partialV D r) D := contDiffOn_partialV hr2 hsol.2.1
  have hh := Energy2.integral_partialU_segment (a := u₁) (b := u) (V := v) hsol.2.1 hdv
    (by simpa only [uIcc_of_le hu] using hseg)
  have hi : (∫ t in u₁..u, partialU D (partialV D r) (t,v)) ≤ 0 := by
    have hn : 0 ≤ ∫ t in u₁..u, -partialU D (partialV D r) (t,v) := by
      apply intervalIntegral.integral_nonneg hu
      intro t ht
      exact neg_nonneg.mpr (BpMon4.gt08_radiusMixedEquation hdev hΛ (hseg t ht)).2.1
    rw [intervalIntegral.integral_neg] at hn
    linarith
  rw [hh] at hi
  linarith

/-- Graph node GT-22#first-order-bounds:
the incoming-radius derivative is nonincreasing along vertical segments;
commutation is justified within the development. -/
theorem gt22_duRadius_le_bottom {k : ℕ} {Λ rIn u v₁ v : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    (hv : v₁ ≤ v) (hseg : ∀ t ∈ Icc v₁ v, (u,t) ∈ D) :
    partialU D r (u,v) ≤ partialU D r (u,v₁) := by
  have hsol := hdev.2.2.2.2.2.1
  have hr2 : ContDiffOn ℝ 2 r D := hsol.2.2.2.1.of_le (by
    have hk := hsol.1; norm_cast at hk ⊢; omega)
  have hdu : ContDiffOn ℝ 1 (partialU D r) D := contDiffOn_partialU hr2 hsol.2.1
  have hh := Energy2.integral_partialV_segment (a := v₁) (b := v) (u := u) hsol.2.1 hdu
    (by simpa only [uIcc_of_le hv] using hseg)
  have hi : (∫ t in v₁..v, partialV D (partialU D r) (u,t)) ≤ 0 := by
    have hn : 0 ≤ ∫ t in v₁..v, -partialV D (partialU D r) (u,t) := by
      apply intervalIntegral.integral_nonneg hv
      intro t ht
      have hp := hseg t ht
      have he := partialU_partialV_comm hr2 hsol.2.1 hp
        (mem_closure_interior_of_isDevelopment hdev hp)
      rw [← he]
      exact neg_nonneg.mpr (BpMon4.gt08_radiusMixedEquation hdev hΛ hp).2.1
    rw [intervalIntegral.integral_neg] at hn
    linarith
  rw [hh] at hi
  linarith

/-- Graph node GT-22#first-order-bounds:
steps A and B on the actual development, before selecting edge extrema. -/
theorem gt22_firstOrderAB {k : ℕ} {Λ rIn u₁ u₂ v₁ v₂ : ℝ} {φd : ℝ → ℝ}
    {D S : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    (H : RectanglePast D S u₁ u₂ v₁ v₂) {p : ℝ × ℝ} (hp : p ∈ S) :
    r p ≤ r (u₁,p.2) ∧
    partialU D r p ≤ partialU D r (p.1,v₁) ∧ partialU D r (p.1,v₁) < 0 ∧
    partialV D r p ≤ partialV D r (u₁,p.2) := by
  have hb := (H.subset hp).1
  have hU : ∀ t ∈ Icc u₁ p.1, (t,p.2) ∈ D :=
    fun t ht => (H.subset (gt22_segmentU H hp t ht)).2
  have hV : ∀ t ∈ Icc v₁ p.2, (p.1,t) ∈ D :=
    fun t ht => (H.subset (gt22_segmentV H hp t ht)).2
  exact ⟨gt22_radius_le_left hdev hΛ hb.1.1 hU,
    gt22_duRadius_le_bottom hdev hΛ hb.2.1 hV,
    BpMon4.gt08_duRadiusNegative hdev hΛ (hV v₁ ⟨le_rfl,hb.2.1⟩),
    gt22_dvRadius_le_left hdev hΛ hb.1.1 hU⟩

/-- Graph node GT-22#first-order-bounds:
the actual compact data edges supply R₁=max_L r, a positive c_B, and C_L;
all three uniform bounds in steps A and B follow on the entire past subset. -/
theorem gt22_firstOrderAB_uniform {k : ℕ} {Λ rIn u₁ u₂ v₁ v₂ : ℝ} {φd : ℝ → ℝ}
    {D S : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    (H : RectanglePast D S u₁ u₂ v₁ v₂) (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) :
    ∃ R₁ c_B C_L : ℝ, 0 < c_B ∧
      R₁ ∈ r '' leftEdge u₁ v₁ v₂ ∧
      (∀ q ∈ leftEdge u₁ v₁ v₂, r q ≤ R₁) ∧
      C_L ∈ (partialV D r) '' leftEdge u₁ v₁ v₂ ∧
      (∀ q ∈ leftEdge u₁ v₁ v₂, partialV D r q ≤ C_L) ∧
      ∀ p ∈ S, r p ≤ R₁ ∧ partialU D r p ≤ -c_B ∧ partialV D r p ≤ C_L := by
  have hsol := hdev.2.2.2.2.2.1
  have hr2 : ContDiffOn ℝ 2 r D := hsol.2.2.2.1.of_le (by
    have hk := hsol.1; norm_cast at hk ⊢; omega)
  have hL : leftEdge u₁ v₁ v₂ ⊆ D := fun q hq => (H.subset (H.left hq)).2
  have hB : bottomEdge u₁ u₂ v₁ ⊆ D := fun q hq => (H.subset (H.bottom hq)).2
  have hLc : IsCompact (leftEdge u₁ v₁ v₂) := isCompact_singleton.prod isCompact_Icc
  have hBc : IsCompact (bottomEdge u₁ u₂ v₁) := isCompact_Icc.prod isCompact_singleton
  have hLn : (leftEdge u₁ v₁ v₂).Nonempty := ⟨(u₁,v₁),rfl,le_rfl,hv⟩
  have hBn : (bottomEdge u₁ u₂ v₁).Nonempty := ⟨(u₁,v₁),⟨le_rfl,hu⟩,rfl⟩
  have hdu := (contDiffOn_partialU (n := 1) hr2 hsol.2.1).continuousOn
  have hdv := (contDiffOn_partialV (n := 1) hr2 hsol.2.1).continuousOn
  obtain ⟨a,ha,hamax⟩ := hLc.exists_isMaxOn hLn (hr2.continuousOn.mono hL)
  obtain ⟨b,hb,hbmax⟩ := hBc.exists_isMaxOn hBn (hdu.mono hB)
  obtain ⟨c,hc,hcmax⟩ := hLc.exists_isMaxOn hLn (hdv.mono hL)
  refine ⟨r a,-partialU D r b,partialV D r c,?_,⟨a,ha,rfl⟩,hamax,
    ⟨c,hc,rfl⟩,hcmax,?_⟩
  · exact neg_pos.mpr (BpMon4.gt08_duRadiusNegative hdev hΛ (hB hb))
  · intro p hp
    have hpR := (H.subset hp).1
    obtain ⟨hr,hU,_hneg,hV⟩ := gt22_firstOrderAB hdev hΛ H hp
    have hbb := hbmax (show (p.1,v₁) ∈ bottomEdge u₁ u₂ v₁ from ⟨hpR.1,rfl⟩)
    change partialU D r (p.1,v₁) ≤ partialU D r b at hbb
    refine ⟨hr.trans (hamax ⟨rfl,hpR.2⟩),?_,hV.trans (hcmax ⟨rfl,hpR.2⟩)⟩
    rw [neg_neg]
    exact hU.trans hbb

/-- Graph node GT-22#first-order-bounds:
Raychaudhuri makes Ω⁻²∂u r nonincreasing along every horizontal segment
of a development; no globally defined derivatives are used. -/
theorem gt22_weightedDu_monotone {k : ℕ} {Λ rIn u₁ u v : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ)
    (hu : u₁ ≤ u) (hseg : ∀ t ∈ Icc u₁ u, (t,v) ∈ D) :
    (Ω2 (u,v))⁻¹*partialU D r (u,v) ≤ (Ω2 (u₁,v))⁻¹*partialU D r (u₁,v) := by
  have hsol := hdev.2.2.2.2.2.1
  have hr2 : ContDiffOn ℝ 2 r D := hsol.2.2.2.1.of_le (by
    have hk := hsol.1; norm_cast at hk ⊢; omega)
  have hΩ1 : ContDiffOn ℝ 1 Ω2 D := hsol.2.2.1.of_le (by
    have hk := hsol.1; norm_cast at hk ⊢; omega)
  have hΩinv : ContDiffOn ℝ 1 (fun p => (Ω2 p)⁻¹) D :=
    hΩ1.inv (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')
  have hreg : ContDiffOn ℝ 1 (fun p => (Ω2 p)⁻¹*partialU D r p) D :=
    hΩinv.mul (contDiffOn_partialU (n := 1) hr2 hsol.2.1)
  have hh := Energy2.integral_partialU_segment (a := u₁) (b := u) (V := v)
    hsol.2.1 hreg (by simpa only [uIcc_of_le hu] using hseg)
  have hn : 0 ≤ ∫ t in u₁..u, -partialU D (fun p => (Ω2 p)⁻¹*partialU D r p) (t,v) := by
    apply intervalIntegral.integral_nonneg hu
    intro t ht
    have hp := hseg t ht
    rw [(hsol.2.2.2.2.2.2 (t,v) hp).2.2.2.1,neg_neg]
    exact mul_nonneg (mul_nonneg (inv_pos.mpr (hsol.2.2.2.2.2.1 (t,v) hp)).le
      (hdev.2.2.2.2.2.2.1 (t,v) hp).1) (sq_nonneg _)
  rw [intervalIntegral.integral_neg,hh] at hn
  linarith

/-- Graph node GT-22#first-order-bounds:
the weighted monotonicity gives the lapse upper bound from the left-edge
ratio Ω²/(-∂u r), whose denominator is strictly positive by GT-08. -/
theorem gt22_lapse_le_leftRatio {k : ℕ} {Λ rIn u₁ u v : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    (hu : u₁ ≤ u) (hseg : ∀ t ∈ Icc u₁ u, (t,v) ∈ D) :
    Ω2 (u,v) ≤ (Ω2 (u₁,v)/(-partialU D r (u₁,v)))*(-partialU D r (u,v)) := by
  have hp := hseg u ⟨hu,le_rfl⟩
  have hl := hseg u₁ ⟨le_rfl,hu⟩
  have hs := hdev.2.2.2.2.2.1
  have hΩ := hs.2.2.2.2.2.1 (u,v) hp
  have hΩl := hs.2.2.2.2.2.1 (u₁,v) hl
  have hdul := BpMon4.gt08_duRadiusNegative hdev hΛ hl
  have hmono := gt22_weightedDu_monotone hdev hu hseg
  have hcross : Ω2 (u,v)*(-partialU D r (u₁,v)) ≤ Ω2 (u₁,v)*(-partialU D r (u,v)) := by
    have ht := mul_le_mul_of_nonneg_right hmono (mul_pos hΩ hΩl).le
    field_simp [hΩ.ne',hΩl.ne'] at ht
    nlinarith only [ht]
  calc Ω2 (u,v) ≤ (Ω2 (u₁,v)*(-partialU D r (u,v)))/(-partialU D r (u₁,v)) :=
        (le_div_iff₀ (neg_pos.mpr hdul)).2 hcross
    _ = _ := by ring

end CriticalCollapse.GtMisc
