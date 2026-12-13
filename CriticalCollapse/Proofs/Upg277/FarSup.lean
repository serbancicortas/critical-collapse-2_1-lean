module

public import CriticalCollapse.Proofs.Upg277.PureToFullJets
public import CriticalCollapse.Proofs.Upg277.ScalarLowSup
public import CriticalCollapse.Proofs.Upg277.GeometryLowSup

@[expose] public section
namespace CriticalCollapse.Upg277
open Set GtCt14 GtCore148 GGGou2 CtxHol Loc4b GtChain176

/-- Graph node C3-UPG(iv), actual far-rectangle top sup bound
(619–622): all ordered C3 scalar/log-lapse and
C4 radius jets are affine in the six pure top edge suprema. The
coefficient is fixed before the fields and edge size, using only the
lower jets, low scalar-forcing cap, radius gap and side lengths.
No compact high-jet cap occurs as an input or in the coefficient. -/
theorem c3Upg_far_sup_low_uniform (r0 K J F ell : ℝ)
    (hr0 : 0 < r0) (hK : 0 ≤ K) (hJ : 0 ≤ J) (hF : 0 ≤ F) (hell : 0 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Λ u0 u1 v0 v1 : ℝ),
      |Λ| ≤ K → u0 < u1 → v0 < v1 → u1-u0 ≤ ell → v1-v0 ≤ ell →
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      let Q := Icc u0 u1 ×ˢ Icc v0 v1
      let ω := fun p => Real.log (Ω p)
      IsDoubleNullSolution 3 Λ Q Ω r φ →
      JetDist 2 Q Ω (fun _ => 0) J → JetDist 3 Q r (fun _ => 0) K →
      JetDist 2 Q φ (fun _ => 0) K → JetDist 2 Q ω (fun _ => 0) K →
      JetDist 1 Q (phiForcing Q r φ) (fun _ => 0) F →
      (∀ p ∈ Q, r0 ≤ r p) → ∀ E : ℝ, 0 ≤ E →
      (∀ u ∈ Icc u0 u1, |pd Q true (pd Q true (pd Q true φ)) (u,v0)| ≤ E) →
      (∀ v ∈ Icc v0 v1, |pd Q false (pd Q false (pd Q false φ)) (u0,v)| ≤ E) →
      (∀ u ∈ Icc u0 u1, |pd Q true (pd Q true (pd Q true ω)) (u,v0)| ≤ E) →
      (∀ v ∈ Icc v0 v1, |pd Q false (pd Q false (pd Q false ω)) (u0,v)| ≤ E) →
      (∀ u ∈ Icc u0 u1, |pd Q true (pd Q true (pd Q true (pd Q true r))) (u,v0)| ≤ E) →
      (∀ v ∈ Icc v0 v1, |pd Q false (pd Q false (pd Q false (pd Q false r))) (u0,v)| ≤ E) →
      JetDist 3 Q φ (fun _ => 0) (C*(1+E)) ∧
      JetDist 3 Q ω (fun _ => 0) (C*(1+E)) ∧
      JetDist 4 Q r (fun _ => 0) (C*(1+E)) := by
  obtain ⟨P,hP,hscalar⟩ := c3Upg_scalar_pure_sup_low_uniform r0 K ell hr0 hK hell
  obtain ⟨G,hG,hgeometry⟩ := c3Upg_geometry_pure_sup_low_uniform K J F ell hK hJ hF hell
  obtain ⟨R,hR,hlow⟩ := c3Upg_geometryForcing_low_uniform K J F hK hJ hF
  let W := 2*K^2+K*J
  let V := G*(1+P)
  let C := 1+K+F+W+R+P+V
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro Λ u0 u1 v0 v1 hΛ hu hv huLen hvLen Ω r φ Q ω hs bΩ br bp bw bF hr E hE eφU eφV eωU eωV erU erV
  have hrad : ∀ p ∈ Q, 0 < r p := fun p hp => hr0.trans_le (hr p hp)
  have cr : ContDiffOn ℝ 4 r Q := by simpa [Q] using hs.2.2.2.1
  have cp := hs.2.2.2.2.1
  have hΩ := hs.2.2.2.2.2.1
  have cw : ContDiffOn ℝ 3 ω Q := hs.2.2.1.log (fun p hp => (hΩ p hp).ne')
  have hΛ2 : |Λ/2| ≤ K := by rw [abs_div]; norm_num; linarith [abs_nonneg Λ]
  have bW : JetDist 1 Q (omegaForcing Λ Q Ω φ) (fun _ => 0) W := by
    have bm := jetBound_mul hs.2.1 hK hK
      (pd_contDiffOn hs.2.1 (cp.of_le (by norm_num)) true)
      (pd_contDiffOn hs.2.1 (cp.of_le (by norm_num)) false)
      (bp.pd_zero true) (bp.pd_zero false)
    have bn := jetDist_neg hs.2.1
      ((pd_contDiffOn hs.2.1 (cp.of_le (by norm_num)) true).mul
        (pd_contDiffOn hs.2.1 (cp.of_le (by norm_num)) false)) contDiffOn_const bm
    have bs := c3Hol_jet_scale hs.2.1 hJ hΛ2 (hs.2.2.1.of_le (by norm_num)) bΩ.lower
    have hh := c3Hol_jet_add hs.2.1
      (((pd_contDiffOn hs.2.1 (cp.of_le (by norm_num)) true).mul
        (pd_contDiffOn hs.2.1 (cp.of_le (by norm_num)) false)).neg)
      (contDiffOn_const.mul (hs.2.2.1.of_le (by norm_num)))
      (by simpa only [neg_zero] using bn) bs
    have hh' : JetDist 1 Q (omegaForcing Λ Q Ω φ) (fun _ => 0) (2^1*K*K+K*J) :=
      hh.congr (fun p _ => rfl) (fun _ _ => rfl)
    convert hh' using 1
    dsimp [W]
    ring
  have bR := (hlow Λ Q hΛ hs.2.1 Ω r φ hs.2.2.1 cr cp hΩ hrad bΩ br bp bw bF).1
  have hpure := hscalar Λ u0 u1 v0 v1 hu hv huLen hvLen Ω r φ hs br bp hr E hE eφU eφV
  have hgeom := hgeometry Λ u0 u1 v0 v1 hΛ hu hv huLen hvLen Ω r φ hs bΩ br bp bw bF hrad
    (P*(1+E)) E (by positivity) hE hpure eωU eωV erU erV
  have hgeom' (d : Bool) (p : ℝ × ℝ) (hp : p ∈ Q) :
      |pd Q d (pd Q d (pd Q d ω)) p| ≤ V*(1+E) ∧
      |pd Q d (pd Q d (pd Q d (pd Q d r))) p| ≤ V*(1+E) := by
    have hcoef : G*(1+P*(1+E)+E)=V*(1+E) := by dsimp [V]; ring
    simpa only [hcoef] using hgeom d p hp
  have hs2 : IsDoubleNullSolution 2 Λ Q Ω r φ :=
    ⟨by norm_num,hs.2.1,hs.2.2.1.of_le (by norm_num),cr.of_le (by norm_num),cp.of_le (by norm_num),hs.2.2.2.2.2⟩
  have heq := ctxHol_mixed_equations hs2 hrad
  have hint := ctxHol_rectangle_closure_interior hu hv
  have hφ : JetDist 3 Q φ (fun _ => 0) (K+F+P*(1+E)) :=
    c3Upg_full_jets_of_pure hs.2.1 hint hK hF (by positivity) cp bp heq.1 bF
      (by simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply,pd,ite_true] using hpure true)
      (by simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply,pd,Bool.false_eq_true,ite_false] using hpure false)
  have hω : JetDist 3 Q ω (fun _ => 0) (K+W+V*(1+E)) :=
    c3Upg_full_jets_of_pure hs.2.1 hint hK hW (by positivity) cw bw heq.2.1 bW
      (by simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply,pd,ite_true] using fun p hp => (hgeom' true p hp).1)
      (by simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply,pd,Bool.false_eq_true,ite_false] using fun p hp => (hgeom' false p hp).1)
  have hr4 : JetDist 4 Q r (fun _ => 0) (K+R+V*(1+E)) :=
    c3Upg_full_jets_of_pure hs.2.1 hint hK hR (by positivity) cr br heq.2.2 bR
      (by simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply,pd,ite_true] using fun p hp => (hgeom' true p hp).2)
      (by simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply,pd,Bool.false_eq_true,ite_false] using fun p hp => (hgeom' false p hp).2)
  have haff (A D : ℝ) (hA : 0 ≤ A) (hAD : A+D ≤ C) : A+D*(1+E) ≤ C*(1+E) := by
    have hm := mul_le_mul_of_nonneg_right hAD (by positivity : 0 ≤ 1+E)
    nlinarith [mul_nonneg hA hE]
  exact ⟨hφ.mono (haff (K+F) P (by positivity) (by dsimp [C]; linarith)),
    hω.mono (haff (K+W) V (by positivity) (by dsimp [C]; linarith)),
    hr4.mono (haff (K+R) V (by positivity) (by dsimp [C]; linarith))⟩

end CriticalCollapse.Upg277
