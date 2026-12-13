module

/- Signed incoming comparison for Proposition 6.4. Proof adapted from
   NonColl/SignedFirstStripForcing.lean for the fixed interface. -/

public import CriticalCollapse.Proofs.Cext206.MixedGeometry
public import CriticalCollapse.Proofs.LocRi191.Radius
public import CriticalCollapse.Proofs.Geom.BPast
public import CriticalCollapse.Proofs.Bnc181.RpLoc
public import CriticalCollapse.Section2.HasCenterData
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace CriticalCollapse.Cond.FirstStripMargin

open Set MeasureTheory Geom DoubleNull LocRi191

set_option autoImplicit false

/-- Lower M4 (L.2399, L.2585). For negative paper labels of magnitude at
most one, the change from the perturbed power chart to the background
power chart costs at most the ratio of the two power indices in an
upper bound for the signed lapse-times-radius forcing. -/
theorem firstStrip_paperForcing_upper
    {q qe n ne ε C x θ v f fe : ℝ}
    (hq : qe ≤ q) (hn : 0 < n) (hne : 0 < ne)
    (hv : 0 < |v|) (hv₁ : |v| ≤ 1)
    (hx : 0 < x) (hx₁ : x ≤ 1) (hθ : 0 ≤ θ)
    (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hC : 0 ≤ C) (hfe : 0 ≤ fe)
    (hIndex : n / ne ≤ 1 + 4 * n * ε)
    (hBg : 2 * n * |v|^q * f ≤ C * x^(q+1))
    (hDiff : 2 * ne * |v|^qe * fe - 2 * n * |v|^q * f ≤ C * ε * x^(q+1-θ)) :
    fe - f ≤ ((1 + 8*n)*C * ε * x^(q+1-θ)) / (2*n*|v|^q) := by
  let W := 2 * n * |v|^q
  let We := 2 * ne * |v|^qe
  let R := 1 + 4 * n * ε
  have hW : 0 < W := mul_pos (by positivity) (Real.rpow_pos_of_pos hv _)
  have hWe : 0 < We := mul_pos (by positivity) (Real.rpow_pos_of_pos hv _)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hRatio : W ≤ R * We := by
    have h := (div_le_iff₀ hne).mp hIndex
    have hpow := Real.rpow_le_rpow_of_exponent_ge hv hv₁ hq
    calc
      W = (2*n)*|v|^q := rfl
      _ ≤ (2*(R*ne))*|v|^qe :=
        mul_le_mul (by dsimp only [R]; linarith only [h]) hpow (Real.rpow_nonneg hv.le _) (by positivity)
      _ = R*We := by dsimp [We]; ring
  have hBg' : W*f ≤ C * x^(q+1-θ) :=
    hBg.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hx hx₁ (by linarith)) hC)
  change We*fe - W*f ≤ C*ε*x^(q+1-θ) at hDiff
  apply (le_div_iff₀ hW).mpr
  calc
    (fe-f)*W ≤ R*(We*fe - W*f) + (4*n*ε)*(W*f) := by
      have h := mul_le_mul_of_nonneg_right hRatio hfe
      dsimp only [R] at h ⊢
      nlinarith only [h]
    _ ≤ R*(C*ε*x^(q+1-θ)) + (4*n*ε)*(C*x^(q+1-θ)) :=
      add_le_add (mul_le_mul_of_nonneg_left hDiff hR)
        (mul_le_mul_of_nonneg_left hBg' (by positivity))
    _ ≤ (1+8*n)*C*ε*x^(q+1-θ) := by
      have hR' : R ≤ 1+4*n := by
        dsimp only [R]
        linarith only [mul_le_mul_of_nonneg_left hε₁ (show 0 ≤ 4*n by positivity)]
      calc
        _ ≤ (1+4*n)*(C*ε*x^(q+1-θ)) + (4*n*ε)*(C*x^(q+1-θ)) :=
          add_le_add (mul_le_mul_of_nonneg_right hR'
            (mul_nonneg (mul_nonneg hC hε) (Real.rpow_nonneg hx.le _))) le_rfl
        _ = _ := by ring

/-- Lower M4. The signed paper forcing integrates against the background
power-chart Jacobian. The bound uses the chart width to the zero ray,
which also bounds the width to the moving negative interface. -/
theorem firstStrip_paperIntegral_upper
    {m s q L : ℝ} {f : ℝ → ℝ}
    (hms : m ≤ s) (hs : s < 0) (hq : q < 1) (hL : 0 ≤ L)
    (hf : ContinuousOn f (Icc m s))
    (hBound : ∀ v ∈ Icc m s, f v ≤ L * ((1-q) * |v|^(-q))) :
    (∫ v in m..s, f v) ≤ L * |m|^(1-q) := by
  let g := fun v : ℝ => (1-q) * |v|^(-q)
  have hd (v : ℝ) (hv : v ∈ Icc m s) :
      HasDerivAt (fun z : ℝ => -(-z)^(1-q)) (g v) v := by
    have hn : v < 0 := hv.2.trans_lt hs
    have h := ((((hasDerivAt_id v).neg).rpow_const (p := 1-q) (Or.inl (neg_ne_zero.mpr hn.ne))).neg)
    change HasDerivAt (fun z : ℝ => -(-z)^(1-q)) (-(-1*(1-q)*(-v)^(1-q-1))) v at h
    have he : g v = -(-1*(1-q)*(-v)^(1-q-1)) := by
      dsimp only [g]
      rw [abs_of_neg hn, show 1-q-1 = -q by ring]
      ring
    exact he ▸ h
  have hg : ContinuousOn g (Icc m s) := by
    apply continuousOn_const.mul
    exact continuous_abs.continuousOn.rpow_const (fun v hv => Or.inl (abs_pos.mpr (hv.2.trans_lt hs).ne).ne')
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := m) (b := s) (f := fun z : ℝ => -(-z)^(1-q))
    (fun v hv => hd v (uIcc_of_le hms ▸ hv)) (hg.intervalIntegrable_of_Icc hms)
  have h := intervalIntegral.integral_mono_on (μ := volume) hms (hf.intervalIntegrable_of_Icc hms)
    ((continuousOn_const.mul hg).intervalIntegrable_of_Icc hms) hBound
  change (∫ v in m..s, f v) ≤ ∫ v in m..s, L * g v at h
  rw [intervalIntegral.integral_const_mul, hFTC] at h
  rw [abs_of_neg (hms.trans_lt hs)]
  exact h.trans (mul_le_mul_of_nonneg_left
    (by linarith only [Real.rpow_nonneg (neg_pos.mpr hs).le (1-q)]) hL)


private theorem lowerSection_incomingRadius
    {a t s Λ : ℝ} (hat : a < t) (hts : t < s)
    {O r φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (hSol : IsDoubleNullSolution 2 Λ (kM a t s) O r φ)
    (hCentre : HasCenterData (kM a t s) F O r φ)
    {u : ℝ} (hu : u ∈ Icc a t) :
    partialU (kM a t s) r (u,s) + 1/2 =
      (Λ/2) * ∫ v in u..s, O (u,v)*r (u,v) := by
  let D := kM a t s
  have hd : MapsTo (fun x : ℝ => (x,x)) (Icc a t) D :=
    fun _ hx => ⟨hx.1,hx.2,le_rfl,hx.2.trans hts.le⟩
  have hAt := hd hu
  have hDiag := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal
    (hSol.2.2.2.1.differentiableOn (by norm_num) _ hAt)
    (fun x hx => (hCentre.1 (x,x) hx).2.mpr rfl)
    ((uniqueDiffOn_Icc hat u hu).mono hd) (hSol.2.1 _ hAt) hAt
  rw [(hCentre.2 (u,u) hAt rfl).1] at hDiag
  have hSeg (v : ℝ) (hv : v ∈ uIcc u s) : (u,v) ∈ D := by
    rw [uIcc_of_le (hu.2.trans hts.le)] at hv
    exact ⟨hu.1,hu.2,hv⟩
  exact improveA3_partialU_identity hSol hSeg
    (fun v hv => Cext206.bn17_mem_closure_interior hat hts (hSeg v hv)) (by linarith only [hDiag])

/-- Lower M4 (L.2399, L.2626–2629). The first-strip contribution has the
extra power `1 - q - θ` of the incoming scale. With the signed Region I
margin, the total forcing orders the incoming radius along the moving
interface. This gives the strict background zero-ray margin on the
incoming slice using only the background's positive radius gap. -/
theorem mainNoncollapsingProposition_lowerSeamMargin_of_powerForcing
    {a t s Λ q qe n ne ε C K k θ rZero : ℝ} {m : ℝ → ℝ}
    (hat : a < t) (hts : t < s) (hs : s < 0) (hΛ : Λ < 0)
    (ha : |a| ≤ 1) (hq : q < 1) (hqe : qe ≤ q)
    (hn : 0 < n) (hne : 0 < ne) (hScale : 2*n*(1-q) = 1)
    (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1-q)
    (hIndex : n / ne ≤ 1 + 4*n*ε)
    (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hSmall : (1+8*n)*C*K^(1-q)*|a|^(1-q-θ) ≤ k)
    {O r φ Oe re φe : ℝ × ℝ → ℝ} {F Fe : ℝ → ℝ}
    (hBgSol : IsDoubleNullSolution 2 Λ (kM a t s) O r φ)
    (hPertSol : IsDoubleNullSolution 2 Λ (kM a t s) Oe re φe)
    (hBgCentre : HasCenterData (kM a t s) F O r φ)
    (hPertCentre : HasCenterData (kM a t s) Fe Oe re φe)
    (hTrace : re (t,s) = r (t,s)) (hGap : r (a,s) < rZero)
    (hCut : ∀ u ∈ Icc a t, m u ∈ Icc u s ∧ |m u| ≤ K*|u|^2)
    (hRegionI : ∀ u ∈ Icc a t,
      (∫ v in u..m u, (Oe (u,v)*re (u,v) - O (u,v)*r (u,v))) ≤ -k*ε*|u|^2)
    (hStrip : ∀ u ∈ Icc a t, ∀ v ∈ Icc (m u) s,
      2*n*|v|^q*(O (u,v)*r (u,v)) ≤ C*|u|^(q+1) ∧
      2*ne*|v|^qe*(Oe (u,v)*re (u,v)) - 2*n*|v|^q*(O (u,v)*r (u,v)) ≤ C*ε*|u|^(q+1-θ)) :
    re (a,s) < rZero := by
  let D := kM a t s
  let f (u v : ℝ) := Oe (u,v)*re (u,v) - O (u,v)*r (u,v)
  have hEdge : MapsTo (fun u : ℝ => (u,s)) (Icc a t) D :=
    fun _ hu => ⟨hu.1,hu.2,hu.2.trans hts.le,le_rfl⟩
  have hPoints (u : ℝ) (hu : u ∈ Icc a t) : MapsTo (fun v : ℝ => (u,v)) (Icc u s) D :=
    fun _ hv => ⟨hu.1,hu.2,hv⟩
  have hContinuous (u : ℝ) (hu : u ∈ Icc a t) : ContinuousOn (f u) (Icc u s) :=
    ((hPertSol.2.2.1.continuousOn.mul hPertSol.2.2.2.1.continuousOn).sub
      (hBgSol.2.2.1.continuousOn.mul hBgSol.2.2.2.1.continuousOn)).comp
      (continuous_const.prodMk continuous_id).continuousOn (hPoints u hu)
  have hSection (u : ℝ) (hu : u ∈ Icc a t) : (∫ v in u..s, f u v) ≤ 0 := by
    have huNeg := hu.2.trans_lt (hts.trans hs)
    have huPos := abs_pos.mpr huNeg.ne
    have huAbs : |u| ≤ |a| := by
      rw [abs_of_neg huNeg, abs_of_neg (hat.trans (hts.trans hs))]
      linarith only [hu.1]
    obtain ⟨hm,hmWidth⟩ := hCut u hu
    let L := (1+8*n)*C*ε*|u|^(q+1-θ)
    have hBound (v : ℝ) (hv : v ∈ Icc (m u) s) : f u v ≤ L*((1-q)*|v|^(-q)) := by
      have hvNeg := hv.2.trans_lt hs
      have huv : u ≤ v := hm.1.trans hv.1
      have hv₁ : |v| ≤ 1 := by
        rw [abs_of_neg hvNeg]
        exact (neg_le_neg huv).trans (by simpa only [abs_of_neg huNeg] using huAbs.trans ha)
      have hp := hPoints u hu ⟨huv,hv.2⟩
      have hFe := mul_nonneg (hPertSol.2.2.2.2.2.1 _ hp).le (hPertCentre.1 _ hp).1
      have h := firstStrip_paperForcing_upper hqe hn hne (abs_pos.mpr hvNeg.ne) hv₁
        huPos (huAbs.trans ha) hθ hε hε₁ hC hFe hIndex (hStrip u hu v hv).1 (hStrip u hu v hv).2
      change f u v ≤ L / (2*n*|v|^q) at h
      rw [div_mul_eq_div_div, div_eq_mul_inv L (2*n), div_eq_mul_inv, ← Real.rpow_neg (abs_nonneg v)] at h
      have hScale' : (2*n)⁻¹ = 1-q := by
        apply inv_eq_of_mul_eq_one_right
        exact hScale
      simpa only [hScale', mul_assoc] using h
    have hInt := firstStrip_paperIntegral_upper hm.2 hs hq (show 0 ≤ L by dsimp [L]; positivity)
      ((hContinuous u hu).mono (Icc_subset_Icc_left hm.1)) hBound
    have hPow := Real.rpow_le_rpow (abs_nonneg _) hmWidth (sub_nonneg.mpr hq.le)
    have hError : L * |m u|^(1-q) ≤ k*ε*|u|^2 := by
      calc
        _ ≤ L * (K*|u|^2)^(1-q) := mul_le_mul_of_nonneg_left hPow (by dsimp [L]; positivity)
        _ = ((1+8*n)*C*K^(1-q)*|u|^(1-q-θ)) * ε * |u|^2 := by
          rw [Real.mul_rpow hK (sq_nonneg _), ← Real.rpow_natCast_mul huPos.le]
          norm_num only [Nat.cast_ofNat]
          have hpow : |u|^(q+1-θ)*|u|^(2*(1-q)) = |u|^(1-q-θ)*|u|^2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_add huPos, ← Real.rpow_add huPos]
            congr 1
            push_cast
            ring
          dsimp only [L]
          calc
            _ = (1+8*n)*C*K^(1-q)*ε*(|u|^(q+1-θ)*|u|^(2*(1-q))) := by ring
            _ = _ := by rw [hpow]; ring
        _ ≤ _ := by
          have hbase := Real.rpow_le_rpow huPos.le huAbs (sub_nonneg.mpr hθ₁)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              ((mul_le_mul_of_nonneg_left hbase (by positivity)).trans hSmall) hε) (sq_nonneg _)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hContinuous u hu).mono (Icc_subset_Icc_right hm.2) |>.intervalIntegrable_of_Icc hm.1)
      ((hContinuous u hu).mono (Icc_subset_Icc_left hm.1) |>.intervalIntegrable_of_Icc hm.2)]
    linarith only [hRegionI u hu, hInt, hError]
  have hD (u : ℝ) (hu : u ∈ Icc a t) :
      HasDerivWithinAt (fun x => re (x,s)-r (x,s))
        (partialU D re (u,s)-partialU D r (u,s)) (Icc a t) u :=
    (Bnc181.hasDerivWithinAt_slice_u
      (hPertSol.2.2.2.1.differentiableOn (by norm_num) _ (hEdge hu)) hEdge).sub
      (Bnc181.hasDerivWithinAt_slice_u
        (hBgSol.2.2.2.1.differentiableOn (by norm_num) _ (hEdge hu)) hEdge)
  have hNonneg (u : ℝ) (hu : u ∈ Icc a t) :
      0 ≤ partialU D re (u,s)-partialU D r (u,s) := by
    have h₁ := lowerSection_incomingRadius hat hts hBgSol hBgCentre hu
    have h₂ := lowerSection_incomingRadius hat hts hPertSol hPertCentre hu
    have hInt {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g D) :
        IntervalIntegrable (fun v => g (u,v)) volume u s :=
      (hg.comp (continuous_const.prodMk continuous_id).continuousOn (hPoints u hu)).intervalIntegrable_of_Icc
        (hu.2.trans hts.le)
    have hI := hSection u hu
    dsimp only [f] at hI
    have heI : IntervalIntegrable (fun v => Oe (u,v)*re (u,v)) volume u s :=
      hInt (g := Oe * re) (hPertSol.2.2.1.continuousOn.mul hPertSol.2.2.2.1.continuousOn)
    have hbI : IntervalIntegrable (fun v => O (u,v)*r (u,v)) volume u s :=
      hInt (g := O * r) (hBgSol.2.2.1.continuousOn.mul hBgSol.2.2.2.1.continuousOn)
    rw [intervalIntegral.integral_sub heI hbI] at hI
    exact sub_nonneg.mpr (by
      have h := mul_nonneg_of_nonpos_of_nonpos (show Λ/2 ≤ 0 by linarith only [hΛ]) hI
      linarith only [h₁,h₂,h])
  have hMono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a t)
    (fun u hu => (hD u hu).continuousWithinAt)
    (fun u hu => (hD u (interior_subset hu)).mono interior_subset)
    (fun u hu => hNonneg u (interior_subset hu))
  have hOrder := hMono (left_mem_Icc.mpr hat.le) (right_mem_Icc.mpr hat.le) hat.le
  change re (a,s)-r (a,s) ≤ re (t,s)-r (t,s) at hOrder
  rw [hTrace, sub_self] at hOrder
  exact (sub_nonpos.mp hOrder).trans_lt hGap

end CriticalCollapse.Cond.FirstStripMargin
