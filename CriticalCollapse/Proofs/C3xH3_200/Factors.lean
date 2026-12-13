module

public import CriticalCollapse.Proofs.Znorm186.All

@[expose] public section
namespace CriticalCollapse.C3xH3_200
open Set ZClass ReadyD179 Znorm186 Loc4 Loc4b Flat Abel GtCt14 Loc4Tame157
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node C3X-H3: within-domain words consume their length in regularity. -/
theorem foldr_regular {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D)
    (w : List Bool) (n : ℕ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (n+w.length : ℕ) f D) :
    ContDiffOn ℝ n (w.foldr (fun b g => pd D b g) f) D := by
  induction w generalizing n with
  | nil => simpa using hf
  | cons b w ih =>
    have hr : ContDiffOn ℝ ((n+1)+w.length : ℕ) f D := by
      convert hf using 1
      simp only [List.length_cons, Nat.add_comm, Nat.add_left_comm]
    exact GC3.pd_contDiffOn hu (ih (n+1) hr) b

/-- Graph node C3X-H3: all lower jets are controlled by the last Z maximum and classical lower norms. -/
theorem lower_jet_norm {t₀ δ α L Z l : ℝ} {n : ℕ} {f : ℝ × ℝ → ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hα : 1/2 < α) (hα1 : α < 1)
    (hL : 0 ≤ L) (hZ : 0 ≤ Z) (hl : 4*L ≤ l) (hlZ : L+Z ≤ l)
    (hf : ContDiffOn ℝ n f (deltaJ t₀ δ))
    (hn : ∀ k ≤ n, fieldOrderNorm k (deltaJ t₀ δ) f ≤ L)
    (hz : zTop n α (deltaJ t₀ δ) f ≤ ENNReal.ofReal Z)
    (w : List Bool) (hw : w.length ≤ n) :
    zNorm α (deltaJ t₀ δ) (w.foldr (fun b g => pd (deltaJ t₀ δ) b g) f) ≤ ENNReal.ofReal l := by
  let D := deltaJ t₀ δ
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hc := isCompact_deltaJ t₀ δ
  have hcl := subset_closure_interior_deltaJ t₀ hδ
  have hsup : ∀ p ∈ D, |w.foldr (fun b g => pd D b g) f p| ≤ L := by
    intro p hp
    exact (abs_foldr_pd_le_orderNorm hc hu hcl (hf.of_le (by exact_mod_cast hw)) w rfl hp).trans (hn _ hw)
  by_cases he : w.length = n
  · have hs := foldr_zSemi_le_size D α w f
    rw [he,weightedSize_eq_zTop] at hs
    exact (add_le_add (supNorm_le_ofReal hsup) (hs.trans hz)).trans
      ((ENNReal.ofReal_add hL hZ).symm.le.trans (ENNReal.ofReal_le_ofReal hlZ))
  · have hw1 : w.length+1 ≤ n := by omega
    have hreg : ContDiffOn ℝ 1 (w.foldr (fun b g => pd D b g) f) D :=
      foldr_regular hu w 1 (hf.of_le (by exact_mod_cast (show 1+w.length ≤ n by omega)))
    have hfirst (i : Bool) : ∀ p ∈ D, |pd D i (w.foldr (fun b g => pd D b g) f) p| ≤ L := by
      intro p hp
      exact (abs_foldr_pd_le_orderNorm hc hu hcl (hf.of_le (by exact_mod_cast hw1))
        (i::w) rfl hp).trans (hn _ hw1)
    exact (zNorm_le_of_bounds_J hδ hδ1 hα hα1 hreg hsup
      (fun p hp => ⟨hfirst true p hp,hfirst false p hp⟩)).trans
      (ENNReal.ofReal_le_ofReal (by linarith))

/-- Graph node C3X-H3 (355–359): the source lower scale dominates all lower jet bounds. -/
theorem smallL3_bounds {Λ α κ η : ℝ} (hκ : 1 ≤ κ) (hα : α < 1) (hη : 0 ≤ η) :
    16 ≤ smallL3 Λ α κ η ∧ 100*bigL2 Λ κ^2 ≤ smallL3 Λ α κ η ∧
      bigL2 Λ κ+3*z2Star Λ α κ η ≤ smallL3 Λ α κ η := by
  let L := bigL2 Λ κ
  let Z := z2Star Λ α κ η
  have hL : 1 ≤ L := by dsimp [L,bigL2,bigM2]; nlinarith [abs_nonneg Λ,sq_nonneg κ]
  have hL0 : 0 ≤ L := by linarith
  have hκ0 : 0 ≤ κ := by linarith
  have hden : 0 < 1-α := by linarith
  have hZ : 0 ≤ Z := by dsimp [Z,z2Star,cA,smallL2,bigL2,bigM2]; positivity
  have hL2 : 1 ≤ L^2 := one_le_pow₀ hL
  have hL5 : L^2 ≤ L^5 := by
    calc L^2 = L^2*1 := by ring
      _ ≤ L^2*L^3 := mul_le_mul_of_nonneg_left (one_le_pow₀ hL) (sq_nonneg L)
      _ = L^5 := by ring
  have hLL : L ≤ L^2 := by nlinarith [sq_nonneg (L-1)]
  have hz := mul_nonneg (show 0 ≤ 100000*L^5-3 by nlinarith) hZ
  change 16 ≤ 10^5*L^5*(1+Z) ∧ 100*L^2 ≤ 10^5*L^5*(1+Z) ∧ L+3*Z ≤ 10^5*L^5*(1+Z)
  norm_num
  constructor
  · nlinarith
  constructor <;> nlinarith

/-- Graph node C3X-H3: all radius, lapse, and scalar lower factors on the actual ball. -/
theorem c3xH3_lowerFieldJets {Λ α t₀ δ : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hΛ : Λ < 0) (hα : 1/2 < α) (hα1 : α < 1) (hδ0 : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)))
    (hδ : δ ≤ delta3X Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F))
    (hX : X ∈ gtCt14Ball Λ t₀ δ F (bigM2 Λ (kappa2 t₀ δ F)))
    (hZ : zTwo α (deltaJ t₀ δ) X ≤ ENNReal.ofReal (z2Star Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F))) :
    (∀ w : List Bool, w.length ≤ 3 → zNorm α (deltaJ t₀ δ)
      (w.foldr (fun b g => pd (deltaJ t₀ δ) b g) X.1) ≤
        ENNReal.ofReal (smallL3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F))) ∧
    (∀ w : List Bool, w.length ≤ 2 → zNorm α (deltaJ t₀ δ)
      (w.foldr (fun b g => pd (deltaJ t₀ δ) b g) X.2.1) ≤
        ENNReal.ofReal (smallL3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F))) ∧
    (∀ w : List Bool, w.length ≤ 2 → zNorm α (deltaJ t₀ δ)
      (w.foldr (fun b g => pd (deltaJ t₀ δ) b g) X.2.2) ≤
        ENNReal.ofReal (smallL3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F))) := by
  let κ := kappa2 t₀ δ F
  let L := bigL2 Λ κ
  let Z := z2Star Λ α κ (etaJ t₀ δ α 2 F)
  let l := smallL3 Λ α κ (etaJ t₀ δ α 2 F)
  have hL : 1 ≤ L := by dsimp [L,bigL2,bigM2]; nlinarith [abs_nonneg Λ,sq_nonneg κ]
  have hL0 : 0 ≤ L := by linarith
  have hκ1 : 1 ≤ κ := le_max_left _ _
  have hκ0 : 0 ≤ κ := by linarith
  have hden : 0 < 1-α := by linarith
  have hη : 0 ≤ etaJ t₀ δ α 2 F := ENNReal.toReal_nonneg
  have hZ0 : 0 ≤ Z := by dsimp [Z,z2Star,cA,smallL2,bigL2,bigM2]; positivity
  have hκ : fC2Norm t₀ δ F ≤ κ := le_max_right _ _
  have hM : 4*(1+|Λ|+fC2Norm t₀ δ F^2) ≤ bigM2 Λ κ := by
    have hn := fC2Norm_nonneg t₀ δ F
    have hs : fC2Norm t₀ δ F^2 ≤ κ^2 := by gcongr
    dsimp [bigM2]; linarith
  have hd := hδ.trans (min_le_left _ _)
  have hd1 : δ ≤ 1 := hd.trans (min_le_left _ _)
  have hdB : δ ≤ min 1 (Real.sqrt (2*bigM2 Λ κ))⁻¹ :=
    le_min hd1 (hd.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  obtain ⟨nr,nw,np⟩ := Loc4Inv163.lowOrder_of_ball hδ0 hΛ hF hM hdB hX
  obtain ⟨_,hl100,hlZ⟩ := smallL3_bounds (Λ := Λ) hκ1 hα1 hη
  have hl : 4*L ≤ l := by dsimp [L,l] at *; nlinarith [sq_nonneg (bigL2 Λ κ-1)]
  have hlZ' : L+Z ≤ l := by change L+3*Z ≤ l at hlZ; linarith
  refine ⟨?_,?_,?_⟩
  · exact lower_jet_norm hδ0 hd1 hα hα1 hL0 hZ0 hl hlZ' hX.1.1 nr
      ((le_self_add.trans le_self_add).trans hZ)
  · exact lower_jet_norm hδ0 hd1 hα hα1 hL0 hZ0 hl hlZ' hX.1.2.1 nw
      ((le_add_self.trans le_self_add).trans hZ)
  · exact lower_jet_norm hδ0 hd1 hα hα1 hL0 hZ0 hl hlZ' hX.1.2.2 np (le_add_self.trans hZ)

end CriticalCollapse.C3xH3_200
