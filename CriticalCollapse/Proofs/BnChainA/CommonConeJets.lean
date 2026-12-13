module

public import CriticalCollapse.Proofs.BnChainA.CommonConeVertex
public import CriticalCollapse.Proofs.Prio9.ReferenceRadiusJets
public import CriticalCollapse.Proofs.Prio9.ReferenceScalarJetsC3
public import CriticalCollapse.Proofs.Prio9.NullJets
public import CriticalCollapse.Proofs.Prio9.BackgroundCentre
public import CriticalCollapse.Proofs.B0ChainB.PaperChart

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set CentreExt B0 B0ChainB Prio9

private theorem restrict_cone_jet {j : ℕ} {f : ℝ → ℝ} {S T : Set ℝ} {x : ℝ}
    (hST : S ⊆ T) (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    (hf : ContDiffOn ℝ j f T) (hx : x ∈ S) :
    iteratedDerivWithin j f S x = iteratedDerivWithin j f T x := by
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_subset hST hS hT hf hx]

/-- BND-O1 corner data. The normalized background traces give every radius and scalar
jet of the actual cone in a coordinate equal to the paper coordinate near
the vertex. The centre datum is scaled by the same factor as the scalar.
All jets in the conclusion are on the full closed cone or centre interval. -/
theorem bndO1_common_cone_jets {Λ uIn a vStar X q ε : ℝ}
    (hΛ : Λ < 0) (hu : uIn < a) (ha : a < vStar) (hv : vStar < 0) (hX : vStar ≤ X)
    {W r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (b0D uIn) W r φ)
    (hd : HasCenterData (b0D uIn) (fun t => -q*Real.log (-t)) W r φ)
    {rc fc : ℝ → ℝ} (cr : ContDiffOn ℝ 4 rc (Icc a X)) (cf : ContDiffOn ℝ 3 fc (Icc a X))
    (hr : EqOn rc (fun v => r (a,v)) (Icc a vStar))
    (hf : EqOn fc (fun v => (1-ε)*φ (a,v)) (Icc a vStar)) :
    let A := fun t : ℝ => -((1-ε)*q)*Real.log (-t)
    rc a = 0 ∧ derivWithin rc (Icc a X) a = 1/2 ∧
    iteratedDerivWithin 2 rc (Icc a X) a = 0 ∧
    iteratedDerivWithin 3 rc (Icc a X) a = |Λ|/4 ∧
    iteratedDerivWithin 4 rc (Icc a X) a = 0 ∧
    fc a = A a ∧ derivWithin fc (Icc a X) a = derivWithin A (Icc uIn a) a / 2 ∧
    iteratedDerivWithin 2 fc (Icc a X) a = (3/8:ℝ)*iteratedDerivWithin 2 A (Icc uIn a) a ∧
    iteratedDerivWithin 3 fc (Icc a X) a = (5/16:ℝ)*iteratedDerivWithin 3 A (Icc uIn a) a := by
  intro A
  let B := fun t : ℝ => -q*Real.log (-t)
  let T := centreTriangle uIn vStar
  let J := Icc a vStar
  let C := Icc uIn vStar
  have hC := hu.trans ha
  have sub : T ⊆ b0D uIn := fun p hp => ⟨hp.1,hp.2.1,hp.2.2.trans_lt hv⟩
  have hT := uniqueDiffOn_centreTriangle hC
  have hsol := Model2.isDoubleNullSolution_mono hs sub hT
  have hdata := LocRi191.hasCenterData_restrict (GtMisc.gt19_solution_two hs) hd sub hT
  have cB : ContDiffOn ℝ 3 B C :=
    contDiffOn_const.mul (contDiffOn_id.neg.log (fun t ht => (neg_pos.mpr (ht.2.trans_lt hv)).ne'))
  obtain ⟨F,cF,hF⟩ := bn07_finiteDatumExtension hC 3 cB
  have hFC : ∀ t ∈ C, deriv F t = deriv B t := by
    intro t ht
    have hB : DifferentiableAt ℝ B t :=
      (differentiableAt_id.neg.log (neg_pos.mpr (ht.2.trans_lt hv)).ne').const_mul (-q)
    rw [← (cF.differentiable (by norm_num) t).derivWithin (uniqueDiffOn_Icc hC t ht),
      ← hB.derivWithin (uniqueDiffOn_Icc hC t ht),derivWithin_congr hF (hF ht)]
  have hdataF : HasCenterData T F W r φ := by
    refine ⟨hdata.1,?_⟩
    intro p hp he
    have ht : p.1 ∈ C := ⟨hp.1,he.le.trans hp.2.2⟩
    rw [hF ht,hFC _ ht]
    exact hdata.2 p hp he
  have hca : a ∈ C := ⟨hu.le,ha.le⟩
  have hja : a ∈ J := ⟨le_rfl,ha.le⟩
  have hMap : MapsTo (fun v : ℝ => (a,v)) J T := fun v hh => ⟨hu.le,hh.1,hh.2⟩
  have hj := uniqueDiffOn_Icc ha
  have hx := uniqueDiffOn_Icc (ha.trans_le hX)
  have hsub : J ⊆ Icc a X := Icc_subset_Icc le_rfl hX
  have hRadius := bn07_referenceRadiusJets hC hsol hdata a hca
  have hScalar := bn07_referenceScalarJets_c3 hC cF hsol hdataF a hca
  have rjet (j : ℕ) (hle : j ≤ 4) : iteratedDerivWithin j rc (Icc a X) a =
      (partialV T)^[j] r (a,a) := by
    rw [← restrict_cone_jet hsub hj hx (cr.of_le (by exact_mod_cast hle)) hja,
      iteratedDerivWithin_congr hr hja]
    exact bn06_null_line_jets hT hj a hMap j (hsol.2.2.2.1.of_le (by exact_mod_cast hle)) a hja
  have fjet (j : ℕ) (hle : j ≤ 3) : iteratedDerivWithin j fc (Icc a X) a =
      (1-ε)*((partialV T)^[j] φ (a,a)) := by
    rw [← restrict_cone_jet hsub hj hx (cf.of_le (by exact_mod_cast hle)) hja,
      iteratedDerivWithin_congr hf hja,iteratedDerivWithin_const_mul_field,
      bn06_null_line_jets hT hj a hMap j (hsol.2.2.2.2.1.of_le (by exact_mod_cast hle)) a hja]
  have cj (j : ℕ) (hle : j ≤ 3) : iteratedDerivWithin j A (Icc uIn a) a =
      (1-ε)*iteratedDeriv j F a := by
    have hEq : A = fun t => (1-ε)*B t := by funext t; dsimp [A,B]; ring
    have hsubC : Icc uIn a ⊆ C := Icc_subset_Icc le_rfl ha.le
    have hh : a ∈ Icc uIn a := ⟨hu.le,le_rfl⟩
    rw [hEq,iteratedDerivWithin_const_mul_field,
      restrict_cone_jet hsubC (uniqueDiffOn_Icc hu) (uniqueDiffOn_Icc hC)
        (cB.of_le (by exact_mod_cast hle)) hh,
      ← iteratedDerivWithin_congr hF hca,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hC)
        ((cF.of_le (by exact_mod_cast hle)).contDiffAt) hca]
  have r0 := rjet 0 (by norm_num)
  have r1 := rjet 1 (by norm_num)
  have r2 := rjet 2 (by norm_num)
  have r3 := rjet 3 (by norm_num)
  have r4 := rjet 4 (by norm_num)
  have f0 := fjet 0 (by norm_num)
  have f1 := fjet 1 (by norm_num)
  have f2 := fjet 2 (by norm_num)
  have f3 := fjet 3 (by norm_num)
  have a0 := cj 0 (by norm_num)
  have a1 := cj 1 (by norm_num)
  simp only [iteratedDerivWithin_zero,iteratedDerivWithin_one,iteratedDeriv_zero,iteratedDeriv_one,
    Function.iterate_succ_apply',Function.iterate_zero_apply] at r0 r1 r2 r3 r4 f0 f1 f2 f3 a0 a1
  obtain ⟨hR0,hR1,hR2,hR3,hR4⟩ := hRadius
  obtain ⟨hF0,hF1,hF2,hF3⟩ := hScalar
  refine ⟨r0.trans hR0,r1.trans hR1,r2.trans hR2,?_,r4.trans hR4,?_,?_,?_,?_⟩
  · rw [r3,hR3,abs_of_neg hΛ]; ring
  · rw [f0,hF0,a0]
  · rw [f1,hF1,a1]; ring
  · rw [f2,hF2,cj 2 (by norm_num)]; ring
  · rw [f3,hF3,cj 3 (by norm_num)]; ring

end CriticalCollapse.BnChainA
