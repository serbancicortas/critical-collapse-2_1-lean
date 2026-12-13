module

public import CriticalCollapse.Proofs.Mgi284.H2Error1Psi
public import CriticalCollapse.Proofs.Mgi284.H2Error1X

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H2#coeff-kappa`, MASS-GAP L512–514: the complete first
absolute error, by the psi-jet decomposition and the source constants 7+10.5. -/
theorem mgH2_error1_model_of_inputs {k : ℕ} {Λ R A At : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) (hA : 0 < A) (hAt : 0 < At)
    (himp : ∀ q ∈ bondiDomain D r u₀ a,
      |q.2 ^ (1 - (1 / 100 : ℝ) / 2) * bondiX D r φ a q| ≤ (A + At) / 30 ∧
        (A + At) / 30 ≤ A + At)
    (hibulk : IntegrableOn (fun q : ℝ × ℝ => q.2 ^ (-(1 / 100 : ℝ)) *
      (partialV (bondiImage D r a) (bondiPsi D r φ a) q ^ 2 / q.2 +
        bondiPsi D r φ a q ^ 2 / q.2 ^ 3)) (bondiDomain D r u₀ a) volume)
    (hebulk : sSup ((fun t => ∫ y in (0 : ℝ)..r (t,a), y ^ (-(1 / 100 : ℝ)) *
      partialV (bondiImage D r a) (bondiPsi D r φ a) (uB D r t,y) ^ 2) '' Ico u₀ a) +
      (∫ q in bondiDomain D r u₀ a, q.2 ^ (-(1 / 100 : ℝ)) *
        (partialV (bondiImage D r a) (bondiPsi D r φ a) q ^ 2 / q.2 +
          bondiPsi D r φ a q ^ 2 / q.2 ^ 3)) ≤ (A ^ 2 + At ^ 2) / 50)
    {r₁ : ℝ} (hr₁ : r₁ ∈ Ioc 0 (r (u₀,a)))
    {u₁ : ℝ} (h01 : u₀ ≤ u₁) (h1a : u₁ < a)
    (h1v : u₁ ≤ generatorV hd hDp hv hu r₁ ⟨hr₁.1.le,hr₁.2⟩) :
    let ρ : ℝ := 1 / 100
    let δ := 1 - Elem.dataMass Λ R φd ρ₀
    let U := bondiImage D r a
    let X := bondiX D r φ a
    let w := bondiW D r φ a
    let gb := bondiGamBar D r a
    let s0 := uB D r u₀
    let s1 := uB D r u₁
    let rad := fun s label => generatorRadius hd hDp hv hu s label
    let E := Real.sqrt (mgH2SupEnergySq U w gb s0 rad
      (mgH2TruncationFamily s0 s1 r₁ (generatorEndTime D r u₀ a)))
    let W := |Λ| / δ * (A + At + 1) ^ 2 / Real.sqrt ρ
    (∫ s in s0..s1, ∫ y in (0 : ℝ)..rad s r₁,
      |y * partialU U gb (s,y) * partialV U X (s,y) *
        (2 * nullDerivative U gb w (s,y) + partialV U w (s,y))|) ≤
      (35 / 2 : ℝ) * r (u₀,a) ^ (1 + ρ) * (W * r (u₀,a)) * E ^ 2 := by
  dsimp only
  let U := bondiImage D r a
  let X := bondiX D r φ a
  let w := bondiW D r φ a
  let gb := bondiGamBar D r a
  let T := fun q => 2 * nullDerivative U gb w q + partialV U w q
  let F := fun q : ℝ × ℝ => q.2 * partialU U gb q * partialV U X q * T q
  let P := fun q : ℝ × ℝ => ((3 / 2 : ℝ) * X q + q.2 * partialV U X q) * partialU U gb q * T q
  let H := fun q : ℝ × ℝ => (3 / 2 : ℝ) * X q * partialU U gb q * T q
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hh := Mgh2292.fullBondi_partials_continuousOn hΛ hd ha hDp hv
  have hXc := (Mgh2292.fullBondi_w_X_C1 hΛ hd ha hDp hv).2.continuousOn
  have hXrc := bondiX_partialV_continuousOn (φ := φ) hΛ hd ha hDp hv
  have hTc : ContinuousOn T U := (continuousOn_const.mul hh.2.2.1).add hh.2.1
  have hFc : ContinuousOn F U := ((continuousOn_snd.mul hh.2.2.2.2.1).mul hXrc).mul hTc
  have hPc : ContinuousOn P U :=
    (((continuousOn_const.mul hXc).add (continuousOn_snd.mul hXrc)).mul hh.2.2.2.2.1).mul hTc
  have hHc : ContinuousOn H U := ((continuousOn_const.mul hXc).mul hh.2.2.2.2.1).mul hTc
  have hcomp := mgH1Imp_weighted_double_mono hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v
    (ρ := 0) (F := fun q => |F q|) (G := fun q => |P q| + |H q|) (by norm_num) hFc.abs
    (fun _ _ _ => by simp only [neg_zero,Real.rpow_zero,one_mul]) (hPc.abs.add hHc.abs)
    (fun _ _ _ => by simp only [neg_zero,Real.rpow_zero,one_mul,Pi.add_apply]) (fun t _ y _ => by
      have heq : F (uB D r t,y) = P (uB D r t,y) - H (uB D r t,y) := by
        dsimp only [F,P,H]; ring
      rw [heq]
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (P (uB D r t,y)) (-H (uB D r t,y)))
  have hlin := mgH1Imp_weighted_bulk_linear hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v
    (ρ := 0) (by norm_num) hPc.abs hHc.abs 1 1
  simp only [neg_zero,Real.rpow_zero,one_mul] at hlin
  rw [hlin] at hcomp
  have hp := mgH2_error1_psi_model_of_inputs hΛ hd hρ₀ hm hDp hv ha2 hu hA hAt himp hibulk hebulk hr₁ h01 h1a h1v
  have hx := mgH2_error1_X_model_of_inputs hΛ hd hρ₀ hm hDp hv ha2 hu hA hAt himp hr₁ h01 h1a h1v
  exact hcomp.trans ((add_le_add hp hx).trans (by ring_nf; exact le_rfl))

end CriticalCollapse.Mgi284
