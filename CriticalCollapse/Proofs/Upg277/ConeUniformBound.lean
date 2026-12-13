module

public import CriticalCollapse.Proofs.Upg277.ConeLapseBound

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull YClass ZClass Cxt273
open scoped ENNReal

/-- Graph node C3-UPG(iv), time-uniform original-cone caps
(619–622): separation eta/2 fixes the scalar and
constraint coefficients before the restart time. The model radius's
fourth jet vanishes identically on the actual cone edge. -/
theorem c3Upg_cone_edges_uniform {Λ R α v0 v1 M ell eta : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hd : MemY3 α R d)
    (hα : 1/2 < α ∧ α < 1) (hη : 0 < eta) (hηv : eta/2 ≤ v0)
    (hv : v0 < v1) (hvR : v1 ≤ 2*R) (hM : 0 ≤ M) (hNorm : yNorm α R d ≤ M)
    (hell : 1 ≤ ell) (hv1 : v1 ≤ ell) :
    let I := Icc v0 v1
    let P := y3Norm α R d
    let H := ((eta/4)^(-(1/2:ℝ))+4*(eta/4)^(-α))/8
    (∀ v ∈ I, |iteratedDerivWithin 3 (fun v => φ (0,v)) I v| ≤ P/8) ∧
    (∀ v ∈ I, |iteratedDerivWithin 3 (fun v => Real.log (Ω (0,v))) I v| ≤
      4*M^2+2*ell*M^2+2*ell*M*P) ∧
    holderSemi1 α I (iteratedDerivWithin 3 (fun v => φ (0,v)) I) ≤ ENNReal.ofReal (H*P) ∧
    holderSemi1 (α-1/2) I (iteratedDerivWithin 3 (fun v => Real.log (Ω (0,v))) I) ≤
      ENNReal.ofReal (6*ell*M^2+(6*ell*M+6*ell^2*M+2*ell^2*M*H)*P) ∧
    (∀ v ∈ I, iteratedDerivWithin 4 (fun v => r (0,v)) I v = 0) := by
  dsimp only
  have hv0 : 0 < v0 := (by positivity : 0 < eta/2).trans_le hηv
  let P := y3Norm α R d
  let H := ((eta/4)^(-(1/2:ℝ))+4*(eta/4)^(-α))/8
  have hP : 0 ≤ P := y3Norm_nonneg
  have hH : ((v0/2)^(-(1/2:ℝ))+4*(v0/2)^(-α))/8 ≤ H := by
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < eta/4)
      (show eta/4 ≤ v0/2 by linarith) (by norm_num : -(1/2:ℝ) ≤ 0)
    have h2 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < eta/4)
      (show eta/4 ≤ v0/2 by linarith) (by linarith only [hα.1] : -α ≤ 0)
    dsimp [H]
    linarith
  obtain ⟨ps,ph⟩ := c3Upg_cone_scalar_bound hdev hd ⟨by linarith only [hα.1],hα.2.le⟩ hv0 hv hvR
  obtain ⟨ws,wh⟩ := c3Upg_cone_lapse_bound hdev hd hα hv0 hv hvR hM hNorm hell hv1
  refine ⟨ps,ws,ph.trans (ENNReal.ofReal_le_ofReal ?_),
    wh.trans (ENNReal.ofReal_le_ofReal ?_),?_⟩
  · have hh := mul_le_mul_of_nonneg_right hH hP
    dsimp [P,H] at hh ⊢
    nlinarith only [hh]
  · have hh := mul_le_mul_of_nonneg_left hH (show 0 ≤ 2*ell^2*M*P by positivity)
    dsimp [P,H] at hh ⊢
    nlinarith only [hh]
  · intro v hv'
    rw [iteratedDerivWithin_congr (fun v hv' =>
      (hdev.2.2.2.2.2.2.2.2 (0,v) ⟨rfl,hv0.le.trans hv'.1,hv'.2.trans hvR⟩).1) hv']
    have he : (fun v : ℝ => v/2) = (fun v => (1/2:ℝ)*id v) := by funext v; dsimp; ring
    rw [he,iteratedDerivWithin_const_mul_field,iteratedDerivWithin_id (h := uniqueDiffOn_Icc hv) hv']
    norm_num

end CriticalCollapse.Upg277
