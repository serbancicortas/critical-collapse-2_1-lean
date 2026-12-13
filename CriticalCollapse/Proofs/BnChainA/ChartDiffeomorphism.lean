module

public import CriticalCollapse.Proofs.BnChainA.JacobianChart
public import CriticalCollapse.Proofs.Model2.DiffeoOf

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set B0

/-- Graph node BNC-02(iv), regularity of the actual integrand
(TeX L.2686): the C3 background lapse
and C4 radius give a positive C3 Jacobian on the closed interval. -/
theorem bnc02_tildeJacobian_C3 {n : ℕ} {uIn V0 ε : ℝ}
    {Ω r : ℝ × ℝ → ℝ} (hV0 : 0 < V0) (hε : 0 < ε)
    (hu : Elem.uEps ε ∈ Ico uIn 0)
    (hΩ : ContDiffOn ℝ 3 Ω (regionExt uIn V0))
    (hr : ContDiffOn ℝ 4 r (regionExt uIn V0))
    (hΩpos : ∀ V ∈ Icc 0 V0, 0 < Ω (Elem.uEps ε,V))
    (hrpos : ∀ V ∈ Icc 0 V0, 0 < partialV (regionExt uIn V0) r (Elem.uEps ε,V)) :
    ContDiffOn ℝ 3 (bnTildeJacobian n uIn V0 Ω r ε) (Icc 0 V0) ∧
      ∀ V ∈ Icc 0 V0, 0 < bnTildeJacobian n uIn V0 Ω r ε V := by
  have hE : regionExt uIn V0 = Ico uIn 0 ×ˢ Icc 0 V0 := by
    ext p
    simp only [regionExt,mem_ofPred_eq,mem_prod,mem_Ico,mem_Icc]
    tauto
  have hD : UniqueDiffOn ℝ (regionExt uIn V0) := by
    rw [hE]
    exact (uniqueDiffOn_Ico uIn 0).prod (uniqueDiffOn_Icc hV0)
  have hm : MapsTo (fun V : ℝ => (Elem.uEps ε,V)) (Icc 0 V0) (regionExt uIn V0) :=
    fun V hV => ⟨hu.1,hu.2,hV.1,hV.2⟩
  have hline : ContDiffOn ℝ 3 (fun V : ℝ => (Elem.uEps ε,V)) (Icc 0 V0) := by fun_prop
  have hΩc := hΩ.comp hline hm
  have hrc := (Calc.contDiffOn_partialV hD hr).comp hline hm
  have hγ := hΩc.div hrc (fun V hV => (hrpos V hV).ne')
  have hb : ContDiffOn ℝ 3 (fun V => 2*|Elem.uEps ε|^(Elem.b0c n^2)/
      (Ω (Elem.uEps ε,V)/partialV (regionExt uIn V0) r (Elem.uEps ε,V))) (Icc 0 V0) :=
    contDiffOn_const.div hγ (fun V hV => (div_pos (hΩpos V hV) (hrpos V hV)).ne')
  have hp (V : ℝ) (hV : V ∈ Icc 0 V0) :
      0 < 2*|Elem.uEps ε|^(Elem.b0c n^2)/
        (Ω (Elem.uEps ε,V)/partialV (regionExt uIn V0) r (Elem.uEps ε,V)) := by
    exact div_pos (mul_pos (by norm_num)
      (Real.rpow_pos_of_pos (abs_pos.mpr (Elem.uEps_neg hε).ne) _))
      (div_pos (hΩpos V hV) (hrpos V hV))
  exact ⟨hb.rpow_const_of_ne (fun V hV => (hp V hV).ne'),
    fun V hV => Real.rpow_pos_of_pos (hp V hV) _⟩

/-- Graph node BNC-02(iv), actual closed-interval diffeomorphism
: the integral chart and its actual
inverse on its full endpoint interval are C4, including endpoints.
The inverse and its endpoint range are constructed in the proof. -/
theorem bnc02_tildeV_C4_diffeomorphism {n : ℕ} {uIn V0 ε : ℝ}
    {Ω r : ℝ × ℝ → ℝ} (hV0 : 0 < V0) (hε : 0 < ε)
    (hu : Elem.uEps ε ∈ Ico uIn 0)
    (hΩ : ContDiffOn ℝ 3 Ω (regionExt uIn V0))
    (hr : ContDiffOn ℝ 4 r (regionExt uIn V0))
    (hΩpos : ∀ V ∈ Icc 0 V0, 0 < Ω (Elem.uEps ε,V))
    (hrpos : ∀ V ∈ Icc 0 V0, 0 < partialV (regionExt uIn V0) r (Elem.uEps ε,V)) :
    0 < bnTildeV n uIn V0 Ω r ε V0 ∧
      DoubleNull.IsIncrDiffeoOn 4 (bnTildeV n uIn V0 Ω r ε)
        (Function.invFunOn (bnTildeV n uIn V0 Ω r ε) (Icc 0 V0))
        (Icc 0 V0) (Icc 0 (bnTildeV n uIn V0 Ω r ε V0)) := by
  let F := bnTildeV n uIn V0 Ω r ε
  have hF0 : F 0=0 := by simp [F,bnTildeV]
  obtain ⟨hj,hjpos⟩ := bnc02_tildeJacobian_C3 (n := n) hV0 hε hu hΩ hr hΩpos hrpos
  have hder := bn10i_coordinate_derivative (n := n) hV0 hu hΩ hr hΩpos hrpos
  have hF : ContDiffOn ℝ 4 F (Icc 0 V0) := by
    apply (contDiffOn_succ_iff_derivWithin (n := 3) (uniqueDiffOn_Icc hV0)).mpr
    refine ⟨fun V hV => (hder V hV).1.differentiableWithinAt,by simp,?_⟩
    exact hj.congr (fun V hV => (hder V hV).2)
  have hpos : ∀ V ∈ Icc 0 V0, 0 < derivWithin F (Icc 0 V0) V := by
    intro V hV
    rw [(hder V hV).2]
    exact hjpos V hV
  have hd := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Icc
    (show (Icc (0:ℝ) V0).Nontrivial from ⟨0,⟨le_rfl,hV0.le⟩,V0,⟨hV0.le,le_rfl⟩,hV0.ne⟩)
    hF (by norm_num) hpos
  have hend : 0 < F V0 := by
    have hm := hd.strictMonoOn ⟨le_rfl,hV0.le⟩ ⟨hV0.le,le_rfl⟩ hV0
    simpa only [hF0] using hm
  have himage : F '' Icc 0 V0 = Icc 0 (F V0) := by
    have he := hF.continuousOn.image_Icc_of_monotoneOn hV0.le hd.strictMonoOn.monotoneOn
    simpa only [hF0] using he
  exact ⟨hend,himage ▸ hd⟩

end CriticalCollapse.BnChainA
