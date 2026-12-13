module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripDomain
public import CriticalCollapse.Proofs.NCData.DifferenceOperators
public import CriticalCollapse.Proofs.Gt36.BondiFields

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set B0 Elem NCData Ri211 Gt36 DoubleNull

/-- IIF-R/IIF-PHI epsilon solution on the common chart (II-F-CLOSE
section 1.1): the physical solution through the matching curve pulls
back to the literal closed first strip, and its incoming partial, radial
outgoing partial, and gamma have their exact source transformations.
Both differentiation domains are explicit, including at the matching edge. -/
theorem firstStrip_epsilon_solution_pullback {n : ℕ} (hn : 4 ≤ n)
    {c Lambda eps uIn : ℝ} (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ)))
    (hLambda : Lambda < 0) (he : 0 < eps) (he16 : eps ≤ 1 / 16)
    (huIn : uIn < Elem.uEps eps) {k : ℕ} (hk : 2 ≤ k) :
    let T := {p : ℝ × ℝ | p.1 ∈ Icc uIn (Elem.uEps eps) ∧
      vCurveEps c Lambda eps p.1 ≤ p.2 ∧ p.2 ≤ vCurveEps c Lambda eps (Elem.uEps eps)}
    let R := regionIEps uIn (Elem.uEps eps) c Lambda eps ∪ T
    let S := firstStripCommonDomain n c Lambda eps uIn
    ∀ O r phi : ℝ × ℝ → ℝ,
      IsDoubleNullSolution k Lambda R O r phi →
      let inv := fun p : ℝ × ℝ => (p.1,B0.b0vOfV n p.2)
      let OV := fun p => O (inv p) * derivWithin (B0.b0vOfV n) (Iio 0) p.2
      let rV := r ∘ inv
      let phiV := phi ∘ inv
      IsDoubleNullSolution k Lambda S OV rV phiV ∧
      ∀ p ∈ T,
        let P := B0.toUV n p
        let J := 2 * (n : ℝ) * |P.2| ^ (2 * (n : ℝ) - 1)
        rV P = r p ∧ phiV P = phi p ∧
        partialU S rV P = partialU R r p ∧ partialU S phiV P = partialU R phi p ∧
        partialV S rV P = J * partialV R r p ∧ partialV S phiV P = J * partialV R phi p ∧
        bondiGamma S OV rV P = bondiGamma R O r p := by
  intro T R S O r phi hSol inv OV rV phiV
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hnR]
  have hc0 : c ≠ 0 := by
    have hfrac : 1 / (2 * (n : ℝ)) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    intro h
    rw [h,zero_pow (by decide : 2 ≠ 0)] at hc
    linarith only [hc,hfrac]
  have hce : cEps c eps ≠ 0 := mul_ne_zero (by linarith only [he16]) hc0
  have hneg (p : ℝ × ℝ) (hp : p ∈ R) : p.2 < 0 := by
    rcases hp with hp | hp
    · exact hp.2.2.2.trans_lt
        (vCurveEps_neg c Lambda eps _ hLambda hce (hp.2.1.trans_lt (Elem.uEps_neg he)))
    · exact hp.2.2.trans_lt (vCurveEps_neg c Lambda eps _ hLambda hce (Elem.uEps_neg he))
  let E := B0.toUV n '' R
  have hchart := background_power_chart (k + 1) hn
  have hid : IsIncrDiffeoOn (k + 1) (id : ℝ → ℝ) id univ univ :=
    ⟨ordConnected_univ,ordConnected_univ,⟨0,mem_univ _,1,mem_univ _,by norm_num⟩,
      fun _ _ => mem_univ _,fun _ _ => mem_univ _,fun _ _ => rfl,fun _ _ => rfl,
      contDiffOn_id,contDiffOn_id,fun _ _ _ _ h => h⟩
  let rep : IsNullReparam (k + 1) id id (B0.b0Vchart n) (B0.b0vOfV n)
      univ univ (Iio 0) (Iio 0) R E :=
    ⟨hid,hchart,fun p hp => ⟨mem_univ _,hneg p hp⟩,rfl⟩
  have hInv (p : ℝ × ℝ) (hp : p ∈ R) : inv (B0.toUV n p) = p :=
    Prod.ext rfl (hchart.leftInvOn (hneg p hp))
  have hr (p : ℝ × ℝ) (hp : p ∈ R) : rV (B0.toUV n p) = r p := congrArg r (hInv p hp)
  have hphi (p : ℝ × ℝ) (hp : p ∈ R) : phiV (B0.toUV n p) = phi p := congrArg phi (hInv p hp)
  have hK : 1 ≤ k := by omega
  have hEV : IsDoubleNullSolution k Lambda E OV rV phiV := by
    apply (isDoubleNullSolution_reparam_iff rep hr hphi ?_).2 hSol
    intro p hp
    change O (inv (B0.toUV n p)) * derivWithin (B0.b0vOfV n) (Iio 0) (B0.b0Vchart n p.2) = _
    rw [hInv p hp,hchart.derivWithin_inv_eq (by omega) (hchart.mapsTo (hneg p hp)),
      hchart.leftInvOn (hneg p hp)]
    simp only [derivWithin_univ,deriv_id',one_mul,div_eq_mul_inv]
  have hsub : S ⊆ E := Set.image_mono (subset_union_right : T ⊆ R)
  have hDig := (firstStripCommonDomain_geometry hn hc hLambda he he16 huIn).1
  refine ⟨Model2.isDoubleNullSolution_mono hEV hsub hDig,?_⟩
  intro p hp P J
  have hpR : p ∈ R := Or.inr hp
  have hpS : P ∈ S := ⟨p,hp,rfl⟩
  have hPV0 := B0.b0Vchart_neg (n := n) (hneg p hpR)
  have hJ := background_inverse_power_jacobian n hPV0
  have hJ0 : 0 < J := mul_pos (mul_pos (by norm_num) hn0) (Real.rpow_pos_of_pos (abs_pos.mpr hPV0.ne) _)
  have transfer {f F : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f R) (hF : ContDiffOn ℝ 1 F E)
      (hEq : ∀ q ∈ R, F (B0.toUV n q) = f q) :
      partialU S F P = partialU R f p ∧ partialV S F P = J * partialV R f p := by
    have e := partials_r_of_reparam rep hK hSol.2.1 hf hEq hpR
    have hd := hF.differentiableOn one_ne_zero P (hsub hpS)
    have eu := Model2.partialU_subset hsub hDig hpS hd
    have ev := Model2.partialV_subset hsub hDig hpS hd
    exact ⟨eu.trans (by simpa only [P,B0.toUV,id_eq,derivWithin_univ,deriv_id',one_mul] using e.1),
      ev.trans (by simpa only [P,J,B0.toUV,id_eq,hJ] using e.2)⟩
  have hRr := transfer (hSol.2.2.2.1.of_le (by exact_mod_cast (show 1 ≤ k + 1 by omega)))
    (hEV.2.2.2.1.of_le (by exact_mod_cast (show 1 ≤ k + 1 by omega))) hr
  have hRp := transfer (hSol.2.2.2.2.1.of_le (by exact_mod_cast hK))
    (hEV.2.2.2.2.1.of_le (by exact_mod_cast hK)) hphi
  refine ⟨hr p hpR,hphi p hpR,hRr.1,hRp.1,hRr.2,hRp.2,?_⟩
  change (O (inv P) * derivWithin (B0.b0vOfV n) (Iio 0) P.2) / partialV S rV P =
    O p / partialV R r p
  change derivWithin (B0.b0vOfV n) (Iio 0) P.2 = J at hJ
  rw [hRr.2,hInv p hpR,hJ,mul_comm (O p) J,mul_div_mul_left _ _ hJ0.ne']

/-- IIF-R/IIF-PHI own-chart Jacobian (II-F-CLOSE section 1.1):
the common-chart Jacobian multiplied by the exact difference-operator
factor is the epsilon power-chart Jacobian at the same physical point. -/
theorem firstStrip_own_chart_jacobian {n : ℕ} (hn : 4 ≤ n) {eps v : ℝ} (hv : v < 0) :
    vEpsFactor n eps (B0.b0Vchart n v) *
        (2 * (n : ℝ) * |B0.b0Vchart n v| ^ (2 * (n : ℝ) - 1)) =
      2 * nEps n eps * |v| ^ ((cEps (b0c n) eps) ^ 2) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hv0 := abs_pos.mpr hv.ne
  have h := (background_power_chart 2 hn).leftInvOn (mem_Iio.mpr hv)
  have hc := b0Par_c_sq n hn
  have hE : (1 - 1 / (2 * (n : ℝ))) * eps * (eps - 2) + b0c n ^ 2 =
      cEps (b0c n) eps ^ 2 := by
    rw [cEps,mul_pow,hc]
    ring
  rw [vEpsFactor,h,background_chart_power_weight hn]
  calc
    _ = 2 * nEps n eps *
        (|v| ^ ((1 - 1 / (2 * (n : ℝ))) * eps * (eps - 2)) * |v| ^ (b0c n ^ 2)) := by
      field_simp
      rfl
    _ = _ := by rw [← Real.rpow_add hv0,hE]

end CriticalCollapse.MiscBGB
