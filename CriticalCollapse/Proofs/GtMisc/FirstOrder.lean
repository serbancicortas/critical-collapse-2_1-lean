module

public import CriticalCollapse.Proofs.GtMisc.ScalarBounds
public import CriticalCollapse.Proofs.GtMisc.Raychaudhuri

@[expose] public section
namespace CriticalCollapse.GtMisc
open Set DoubleNull

/--, GT-22 steps A–D: the complete bounded
first-order solution jet and pure second radius derivatives on S. Every partial
is within the original frozen development domain D; omega is log Ω². -/
structure FirstOrderBound (D S : Set (ℝ × ℝ)) (C : ℝ)
    (Ω2 r φ : ℝ × ℝ → ℝ) : Prop where
  radius : ∀ p ∈ S, r p ≤ C
  incomingRadius : ∀ p ∈ S, |partialU D r p| ≤ C
  outgoingRadius : ∀ p ∈ S, |partialV D r p| ≤ C
  lapse : ∀ p ∈ S, Ω2 p ≤ C
  inverseLapse : ∀ p ∈ S, (Ω2 p)⁻¹ ≤ C
  scalarGradient : ∀ p ∈ S, |partialU D φ p| + |partialV D φ p| ≤ C
  logLapse : ∀ p ∈ S, |Real.log (Ω2 p)| ≤ C
  incomingLogLapse : ∀ p ∈ S, |partialU D (fun q => Real.log (Ω2 q)) p| ≤ C
  outgoingLogLapse : ∀ p ∈ S, |partialV D (fun q => Real.log (Ω2 q)) p| ≤ C
  pureIncomingRadius : ∀ p ∈ S, |partialU D (partialU D r) p| ≤ C
  pureOutgoingRadius : ∀ p ∈ S, |partialV D (partialV D r) p| ≤ C
  scalarValue : ∀ p ∈ S, |φ p| ≤ C

/-- Graph node GT-22#first-order-bounds:
all first-order bounds and pure second radius bounds on the past subset.
Every coefficient is chosen from |Lambda|, r₀, the two lengths, and compact
edge sups before varying the point of S; no interior size premise is imposed. -/
theorem gt22_firstOrderBound {k : ℕ} {Λ rIn u₁ u₂ v₁ v₂ r₀ : ℝ}
    {φd : ℝ → ℝ} {D S : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    (H : RectanglePast D S u₁ u₂ v₁ v₂) (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂)
    (hr₀ : 0 < r₀) (hr : ∀ p ∈ S, r₀ ≤ r p) :
    ∃ C > 0, FirstOrderBound D S C Ω2 r φ := by
  obtain ⟨G,hG,hgeom⟩ := gt22_geometryBounds hdev hΛ H hu hv
  obtain ⟨P,hP,hscalar⟩ := gt22_scalarGradientBounds hdev hΛ H hu hv hr₀ hr
  have hs := hdev.2.2.2.2.2.1
  have hk2 : (2 : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast hs.1
  have hφ2 : ContDiffOn ℝ 2 φ D := hs.2.2.2.2.1.of_le hk2
  have hω2 : ContDiffOn ℝ 2 (fun p => Real.log (Ω2 p)) D :=
    (hs.2.2.1.of_le hk2).log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have hωU := (contDiffOn_partialU (n := 1) hω2 hs.2.1).continuousOn
  have hωV := (contDiffOn_partialV (n := 1) hω2 hs.2.1).continuousOn
  obtain ⟨A₀,hA₀,hA₀b⟩ := gt22_edgeBound H hω2.continuousOn
  obtain ⟨Aᵤ,hAᵤ,hAᵤb⟩ := gt22_edgeBound H hωU
  obtain ⟨Aᵥ,hAᵥ,hAᵥb⟩ := gt22_edgeBound H hωV
  obtain ⟨Aφ,hAφ,hAφb⟩ := gt22_edgeBound H hφ2.continuousOn
  have hφU : ∀ p ∈ S, |partialU D φ p| ≤ P := by
    intro p hp
    have he := hscalar p hp
    linarith [abs_nonneg (partialV D φ p)]
  have hφV : ∀ p ∈ S, |partialV D φ p| ≤ P := by
    intro p hp
    have he := hscalar p hp
    linarith [abs_nonneg (partialU D φ p)]
  let B := P^2 + |Λ| / 2*G
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hωmix : ∀ p ∈ S, |partialU D (partialV D (fun q => Real.log (Ω2 q))) p| ≤ B := by
    intro p hp
    have hpD := (H.subset hp).2
    have he := (hs.2.2.2.2.2.2 p hpD).2.2.1
    have hid : partialU D (partialV D (fun q => Real.log (Ω2 q))) p=
        -(partialU D φ p*partialV D φ p)+Λ/2*Ω2 p := by linarith only [he]
    rw [hid]
    calc _ ≤ |partialU D φ p| * |partialV D φ p| + (|Λ| / 2)*Ω2 p := by
          have ht := abs_add_le (-(partialU D φ p*partialV D φ p)) (Λ/2*Ω2 p)
          simpa only [abs_neg,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_pos (hs.2.2.2.2.2.1 p hpD)] using ht
      _ ≤ P*P+(|Λ| / 2)*G :=
        add_le_add (mul_le_mul (hφU p hp) (hφV p hp) (abs_nonneg _) hP.le)
          (mul_le_mul_of_nonneg_left (hgeom p hp).2.2.2 (by positivity))
      _ = B := by dsimp [B]; ring
  let W₁ := Aᵤ+Aᵥ+((u₂-u₁)+(v₂-v₁))*B
  have hu0 : 0 ≤ u₂-u₁ := sub_nonneg.mpr hu
  have hv0 : 0 ≤ v₂-v₁ := sub_nonneg.mpr hv
  have hW₁ : 0 < W₁ := by dsimp [W₁]; positivity
  have hωUb : ∀ p ∈ S, |partialU D (fun q => Real.log (Ω2 q)) p| ≤ W₁ := by
    intro p hp
    have hpR := (H.subset hp).1
    have hh := gt22_partialU_bound hdev H hω2 hB hωmix hp
    have he := hAᵤb (p.1,v₁) (Or.inr ⟨hpR.1,rfl⟩)
    dsimp only [W₁]
    nlinarith [mul_nonneg hu0 hB]
  have hωVb : ∀ p ∈ S, |partialV D (fun q => Real.log (Ω2 q)) p| ≤ W₁ := by
    intro p hp
    have hpR := (H.subset hp).1
    have hh := gt22_partialV_bound hdev H hω2 hB hωmix hp
    have he := hAᵥb (u₁,p.2) (Or.inl ⟨rfl,hpR.2⟩)
    dsimp only [W₁]
    nlinarith [mul_nonneg hv0 hB]
  let W₀ := A₀+(u₂-u₁)*W₁
  have hW₀ : 0 < W₀ := by dsimp [W₀]; positivity
  have hωb : ∀ p ∈ S, |Real.log (Ω2 p)| ≤ W₀ := by
    intro p hp
    have hpR := (H.subset hp).1
    exact (gt22_value_bound hdev H (hω2.of_le (by norm_num)) hW₁.le hωUb hp).trans
      (add_le_add (hA₀b _ (Or.inl ⟨rfl,hpR.2⟩)) le_rfl)
  have hΩinv : ∀ p ∈ S, (Ω2 p)⁻¹ ≤ Real.exp W₀ := by
    intro p hp
    have hpos := hs.2.2.2.2.2.1 p (H.subset hp).2
    have he : (Ω2 p)⁻¹=Real.exp (-Real.log (Ω2 p)) := by rw [Real.exp_neg,Real.exp_log hpos]
    rw [he]
    apply Real.exp_le_exp.mpr
    exact (neg_le_abs _).trans (hωb p hp)
  let R₂ := W₁*G+G*P^2
  have hR₂ : 0 ≤ R₂ := by dsimp [R₂]; positivity
  have hrr : ∀ p ∈ S,
      |partialU D (partialU D r) p| ≤ R₂ ∧ |partialV D (partialV D r) p| ≤ R₂ := by
    intro p hp
    have hpD := (H.subset hp).2
    obtain ⟨hU,hV⟩ := gt22_pureRadius_equations hs hpD
    have hrabs : |r p| ≤ G := by
      rw [abs_of_nonneg (hdev.2.2.2.2.2.2.1 p hpD).1]
      exact (hgeom p hp).1
    constructor
    · rw [hU]
      calc _ ≤ |partialU D (fun q => Real.log (Ω2 q)) p| * |partialU D r p| + |r p| * |partialU D φ p|^2 := by
            have ht := abs_sub
              (partialU D (fun q => Real.log (Ω2 q)) p*partialU D r p) (r p*partialU D φ p^2)
            rw [abs_mul,abs_mul,abs_pow] at ht
            exact ht
        _ ≤ W₁*G+G*P^2 :=
          add_le_add (mul_le_mul (hωUb p hp) (hgeom p hp).2.1 (abs_nonneg _) hW₁.le)
            (mul_le_mul hrabs (pow_le_pow_left₀ (abs_nonneg _) (hφU p hp) 2) (sq_nonneg _) hG.le)
    · rw [hV]
      calc _ ≤ |partialV D (fun q => Real.log (Ω2 q)) p| * |partialV D r p| + |r p| * |partialV D φ p|^2 := by
            have ht := abs_sub
              (partialV D (fun q => Real.log (Ω2 q)) p*partialV D r p) (r p*partialV D φ p^2)
            rw [abs_mul,abs_mul,abs_pow] at ht
            exact ht
        _ ≤ W₁*G+G*P^2 :=
          add_le_add (mul_le_mul (hωVb p hp) (hgeom p hp).2.2.1 (abs_nonneg _) hW₁.le)
            (mul_le_mul hrabs (pow_le_pow_left₀ (abs_nonneg _) (hφV p hp) 2) (sq_nonneg _) hG.le)
  let P₀ := Aφ+(u₂-u₁)*P
  have hP₀ : 0 < P₀ := by dsimp [P₀]; positivity
  have hφb : ∀ p ∈ S, |φ p| ≤ P₀ := by
    intro p hp
    have hpR := (H.subset hp).1
    exact (gt22_value_bound hdev H (hφ2.of_le (by norm_num)) hP.le hφU hp).trans
      (add_le_add (hAφb _ (Or.inl ⟨rfl,hpR.2⟩)) le_rfl)
  let C := 1+G+P+W₀+W₁+Real.exp W₀+R₂+P₀
  have hC : 0 < C := by dsimp [C]; positivity
  have hCG : G ≤ C := by dsimp [C]; linarith [Real.exp_pos W₀]
  have hCP : P ≤ C := by dsimp [C]; linarith [Real.exp_pos W₀]
  have hCW₀ : W₀ ≤ C := by dsimp [C]; linarith [Real.exp_pos W₀]
  have hCW₁ : W₁ ≤ C := by dsimp [C]; linarith [Real.exp_pos W₀]
  have hCE : Real.exp W₀ ≤ C := by dsimp [C]; linarith
  have hCR₂ : R₂ ≤ C := by dsimp [C]; linarith [Real.exp_pos W₀]
  have hCP₀ : P₀ ≤ C := by dsimp [C]; linarith [Real.exp_pos W₀]
  exact ⟨C,hC,fun p hp => ((hgeom p hp).1).trans hCG,
    fun p hp => ((hgeom p hp).2.1).trans hCG,
    fun p hp => ((hgeom p hp).2.2.1).trans hCG,
    fun p hp => ((hgeom p hp).2.2.2).trans hCG,
    fun p hp => (hΩinv p hp).trans hCE,fun p hp => (hscalar p hp).trans hCP,
    fun p hp => (hωb p hp).trans hCW₀,fun p hp => (hωUb p hp).trans hCW₁,
    fun p hp => (hωVb p hp).trans hCW₁,fun p hp => (hrr p hp).1.trans hCR₂,
    fun p hp => (hrr p hp).2.trans hCR₂,fun p hp => (hφb p hp).trans hCP₀⟩

/-- Graph node GT-22#first-order-bounds:
the complete source conclusion, including R₁=max_L r, the strictly negative
bottom-edge gap c_B, the left outgoing derivative maximum C_L, and all
uniform first-order and pure second radius bounds. -/
theorem gt22_firstOrderBounds {k : ℕ} {Λ rIn u₁ u₂ v₁ v₂ r₀ : ℝ}
    {φd : ℝ → ℝ} {D S : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    (H : RectanglePast D S u₁ u₂ v₁ v₂) (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂)
    (hr₀ : 0 < r₀) (hr : ∀ p ∈ S, r₀ ≤ r p) :
    ∃ R₁ c_B C_L C : ℝ, 0 < c_B ∧ 0 < C ∧
      R₁ ∈ r '' leftEdge u₁ v₁ v₂ ∧ (∀ q ∈ leftEdge u₁ v₁ v₂, r q ≤ R₁) ∧
      C_L ∈ (partialV D r) '' leftEdge u₁ v₁ v₂ ∧
      (∀ q ∈ leftEdge u₁ v₁ v₂, partialV D r q ≤ C_L) ∧
      FirstOrderBound D S C Ω2 r φ ∧
      ∀ p ∈ S, r p ≤ R₁ ∧ partialU D r p ≤ -c_B ∧ partialV D r p ≤ C_L := by
  obtain ⟨R₁,c_B,C_L,hc,hR,hRmax,hCL,hCLmax,hAB⟩ := gt22_firstOrderAB_uniform hdev hΛ H hu hv
  obtain ⟨C,hC,hbound⟩ := gt22_firstOrderBound hdev hΛ H hu hv hr₀ hr
  exact ⟨R₁,c_B,C_L,C,hc,hC,hR,hRmax,hCL,hCLmax,hbound,hAB⟩

end CriticalCollapse.GtMisc
