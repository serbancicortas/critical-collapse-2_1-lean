module

public import CriticalCollapse.Proofs.RiEps.DifferenceLapseSource
public import CriticalCollapse.Proofs.RiEps.DifferenceLapseBounds

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.3, Step 3): the actual
second-u logarithmic lapse difference is controlled by its centre jet
and the lower scalar/lapse rows. The six scalar source products are
estimated internally and integrated by an explicit power primitive,
which produces the second theta inverse. This is a component awaiting
instantiation from the complete graph predecessor conclusions. -/
theorem lapseDifference_secondU_weighted (B : ℝ) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ {D : Set (ℝ × ℝ)} {Lambda eps theta : ℝ}
      {O r phi OE rE phiE : ℝ × ℝ → ℝ},
      IsDoubleNullSolution 3 Lambda D O r phi →
      IsDoubleNullSolution 3 Lambda D OE rE phiE →
      D ⊆ closure (interior D) → |Lambda/2| ≤ B →
      0 ≤ eps → eps ≤ 1 → 0 < theta → theta ≤ 1 →
      ∀ {u v : ℝ}, u ≤ v → v < 0 → -u ≤ 1 →
      (∀ t ∈ Icc u v, (u,t) ∈ D) →
      let U := -u
      let L := fun q => Real.log (O q)
      let LE := fun q => Real.log (OE q)
      let DL := fun q => LE q-L q
      let dp := scalarDifference phi phiE eps
      |partialU D (partialU D DL) (u,u)| ≤ B*eps/U^2 →
      (∀ t ∈ Icc u v,
        let X := U/(-t)
        |partialU D (partialU D dp) (u,t)| ≤ B*(eps/theta)/U^2*X^(1/2:ℝ)*X^theta ∧
        |partialU D dp (u,t)| ≤ B*eps ∧
        |partialV D phiE (u,t)| ≤ B/U*X^(1/2:ℝ) ∧
        |partialU D (partialV D phiE) (u,t)| ≤ B/U^2*X^(1/2:ℝ) ∧
        |partialU D (partialU D phi) (u,t)| ≤ B/U^2*X^(1/2:ℝ) ∧
        |partialV D dp (u,t)| ≤ B*(eps/theta)/U*X^(1/2:ℝ)*X^theta ∧
        |partialU D phi (u,t)| ≤ B/U ∧
        |partialU D (partialV D dp) (u,t)| ≤ B*(eps/theta)/U^2*X^(1/2:ℝ)*X^theta ∧
        |partialV D phi (u,t)| ≤ B/U*X^(1/2:ℝ) ∧
        |partialU D (partialV D phi) (u,t)| ≤ B/U^2*X^(1/2:ℝ) ∧
        |partialU D LE (u,t)| ≤ B/U ∧ |partialU D DL (u,t)| ≤ B*eps/U ∧
        ∃ A : ℝ, A*U^2 ≤ B*X ∧
          |OE (u,t)-O (u,t)| ≤ B*(eps/theta)*A*X^theta ∧ |O (u,t)| ≤ B*A) →
      |partialU D (partialU D DL) (u,v)| ≤ C*eps*(theta⁻¹)^2/U^2*(U/(-v))^theta ∧
      |partialV D (partialU D (partialU D DL)) (u,v)| ≤
        C*eps*theta⁻¹/U^3*(U/(-v))^(1+theta) := by
  let K := 8*B^2+2*B^4
  let C := 1+B+K
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hCB : B ≤ C := by dsimp [C]; linarith only [hK]
  have hCK : K ≤ C := by dsimp [C]; linarith only [hB]
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro D Lambda eps theta O r phi OE rE phiE hs he hclosure hl heps heps1 ht ht1
    u v huv hv hU1 hsegment U L LE DL dp hcentre hrows
  have hu : u < 0 := huv.trans_lt hv
  have hU : 0 < U := neg_pos.mpr hu
  have hV : 0 < -v := neg_pos.mpr hv
  have hX : 1 ≤ U/(-v) := (one_le_div hV).2 (by dsimp [U]; linarith only [huv])
  have hL : ContDiffOn ℝ 3 L D := hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hLE : ContDiffOn ℝ 3 LE D := he.2.2.1.log (fun q hq => (he.2.2.2.2.2.1 q hq).ne')
  have hDL : ContDiffOn ℝ 3 DL D := hLE.sub hL
  let Y := partialU D (partialU D DL)
  have hY : ContDiffOn ℝ 1 Y D :=
    contDiffOn_partialU (n := 1) (contDiffOn_partialU (n := 2) hDL hs.2.1) hs.2.1
  have hsource (t : ℝ) (htm : t ∈ Icc u v) :
      |partialV D Y (u,t)| ≤ K*(eps/theta)/U^3*(U/(-t))^(1+theta) := by
    have hVt : 0 < -t := neg_pos.mpr (htm.2.trans_lt hv)
    have hXt : 1 ≤ U/(-t) := (one_le_div hVt).2 (by dsimp [U]; linarith only [htm.1])
    have hXt0 : 0 < U/(-t) := div_pos hU hVt
    have hW2 : ((U/(-t))^(1/2:ℝ))^2 = U/(-t) := by
      rw [← Real.rpow_mul_natCast hXt0.le]; norm_num
    obtain ⟨hydu,hdu,hpvE,hpuvE,hy,ha,hpu,hau,hpv,hpuv,hluE,hdlu,A,hA,hdO,hO⟩ := hrows t htm
    rw [lapseDifference_secondU_transport hs he hclosure (hsegment t htm)]
    have H := lapseDifference_secondU_source_algebra hB hU hU1
      (Real.one_le_rpow hXt (by norm_num : (0:ℝ) ≤ 1/2))
      (Real.one_le_rpow hXt ht.le) heps heps1 ht ht1
      (by rwa [hW2]) hl hydu hdu hpvE hpuvE hy ha hpu hau hy hpv hpuv hdO hluE hO hdlu
    calc
      _ ≤ K*(eps/theta)/U^3*((U/(-t))^(1/2:ℝ))^2*(U/(-t))^theta := H
      _ = _ := by rw [hW2,Real.rpow_add hXt0]; simp only [Real.rpow_one]; ring
  have hcont : ContinuousOn (fun t => Y (u,t)) (Icc u v) :=
    hY.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hsegment
  have hdY (t : ℝ) (htm : t ∈ Ioo u v) :
      HasDerivAt (fun t => Y (u,t)) (partialV D Y (u,t)) t := by
    have H := (hY.differentiableOn (by norm_num) _ (hsegment t ⟨htm.1.le,htm.2.le⟩)).hasFDerivWithinAt.comp_hasDerivWithinAt t
      ((hasDerivAt_const t u).prodMk (hasDerivAt_id t)).hasDerivWithinAt hsegment
    exact H.hasDerivAt (Icc_mem_nhds htm.1 htm.2)
  have hpw : U^(1+theta)/U^3 = U^(theta-2) := by
    rw [← Real.rpow_natCast U 3,← Real.rpow_sub hU]
    congr 1
    ring
  have H := transport_power_bound huv hv (M := K*(eps/theta)*U^(theta-2))
    (by positivity) ht hcont hdY (by
      intro t htm
      have hVt : 0 < -t := neg_pos.mpr (lt_trans htm.2 hv)
      calc
        _ ≤ K*(eps/theta)/U^3*(U/(-t))^(1+theta) := hsource t ⟨htm.1.le,htm.2.le⟩
        _ = (K*(eps/theta))*(U^(1+theta)/U^3)*(-t)^(-1-theta) := by
          rw [Real.div_rpow hU.le hVt.le,
            show -1-theta = -(1+theta) from by ring,Real.rpow_neg hVt.le]
          ring
        _ = _ := by rw [hpw])
  have hout : (K*(eps/theta)*U^(theta-2)/theta)*(-v)^(-theta) =
      K*eps*(theta⁻¹)^2/U^2*(U/(-v))^theta := by
    rw [Real.div_rpow hU.le hV.le,Real.rpow_neg hV.le,
      Real.rpow_sub hU,Real.rpow_two]
    ring
  have hi : 1 ≤ theta⁻¹ := (one_le_inv₀ ht).2 ht1
  have hi2 : 1 ≤ (theta⁻¹)^2 := one_le_pow₀ hi
  have hc : B*eps/U^2 ≤ B*eps*(theta⁻¹)^2/U^2*(U/(-v))^theta := by
    calc
      _ = B*eps*1/U^2*1 := by ring
      _ ≤ _ := by gcongr; exact Real.one_le_rpow hX ht.le
  refine ⟨?_,?_⟩
  · calc
      _ ≤ B*eps/U^2+(K*(eps/theta)*U^(theta-2)/theta)*(-v)^(-theta) := H.trans (by gcongr)
      _ ≤ (B+K)*eps*(theta⁻¹)^2/U^2*(U/(-v))^theta := by
        rw [hout]
        calc
          _ ≤ B*eps*(theta⁻¹)^2/U^2*(U/(-v))^theta+K*eps*(theta⁻¹)^2/U^2*(U/(-v))^theta := add_le_add hc le_rfl
          _ = _ := by ring
      _ ≤ C*eps*(theta⁻¹)^2/U^2*(U/(-v))^theta := by gcongr; dsimp [C]; linarith only []
  · calc
      _ ≤ K*(eps/theta)/U^3*(U/(-v))^(1+theta) := hsource v ⟨huv,le_rfl⟩
      _ ≤ C*(eps/theta)/U^3*(U/(-v))^(1+theta) := by gcongr
      _ = _ := by ring

end CriticalCollapse.RiEps
