module

public import CriticalCollapse.Proofs.Prio10.WholeSlopes
public import CriticalCollapse.Proofs.BdFam.LowRegularity
public import CriticalCollapse.Proofs.Rrx294.CoordinateDerivative

@[expose] public section
namespace CriticalCollapse.Prio10
open Set Gt36 BdFam MeasureTheory Rrx294

/-- Source coordinate L.2686: a positive continuous background Bondi
coefficient gives a strictly increasing closed strip chart fixing zero. -/
theorem bd_whole_chart_map {D : Set (ℝ × ℝ)} {t V eps a Lambda : ℝ}
    {O r phi : ℝ × ℝ → ℝ} (ht : t < 0) (hV : V < 0)
    (hsol : IsDoubleNullSolution 3 Lambda D O r phi)
    (hJ : ∀ p ∈ D, 0 < partialV D r p)
    (hSlice : ∀ x ∈ Icc V 0, (t,x) ∈ D) :
    let w := tildeV eps a |t| (fun x => bondiGamma D O r (t,x))
    w V < 0 ∧ w 0 = 0 ∧ MapsTo w (Icc V 0) (Icc (w V) 0) := by
  intro w
  have hG : ContinuousOn (bondiGamma D O r) D :=
    (hsol.2.2.1.div (Calc.contDiffOn_partialV hsol.2.1 hsol.2.2.2.1)
      (fun p hp => (hJ p hp).ne')).continuousOn
  have hg (x : ℝ) (hx : x ∈ Icc V 0) : 0 < bondiGamma D O r (t,x) :=
    div_pos (hsol.2.2.2.2.2.1 _ (hSlice x hx)) (hJ _ (hSlice x hx))
  have ht0 := abs_pos.mpr ht.ne
  have hbase (x : ℝ) (hx : x ∈ Icc V 0) : 0 < 2 * |t| ^ a / bondiGamma D O r (t,x) :=
    div_pos (by positivity) (hg x hx)
  have hc : ContinuousOn (fun x => (2 * |t| ^ a / bondiGamma D O r (t,x)) ^
      (eps * (2-eps))) (Icc V 0) :=
    (continuousOn_const.div
      (hG.comp (continuous_const.prodMk continuous_id).continuousOn hSlice)
      (fun x hx => (hg x hx).ne')).rpow_const (fun x hx => Or.inl (hbase x hx).ne')
  have hd x (hx : x ∈ Icc V 0) := tildeV_hasDerivWithinAt hx hc
  have hm : StrictMonoOn w (Icc V 0) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc V 0)
    · exact fun x hx => (hd x hx).continuousWithinAt
    · intro x hx
      exact (hd x (interior_subset hx)).mono interior_subset
    · intro x hx
      exact Real.rpow_pos_of_pos (hbase x (interior_subset hx)) _
  have hz : w 0 = 0 := intervalIntegral.integral_same
  have h0 : 0 ∈ Icc V 0 := ⟨hV.le,le_rfl⟩
  have hL : V ∈ Icc V 0 := ⟨le_rfl,hV.le⟩
  exact ⟨(hm hL h0 hV).trans_le hz.le,hz,fun _ hx =>
    ⟨hm.monotoneOn hL hx hx.1,(hm.monotoneOn hx h0 hx.2).trans hz.le⟩⟩

/-- BD-GBAR (P65-BONDI-DIFFS L.156–168), the slice estimate with the two
slope bounds supplied separately on their own chart domains. -/
theorem bd_gbar_from_slopes {n : ℕ} (hn : 4 ≤ n)
    {D E : Set (ℝ × ℝ)} {O r phi Oe re phie : ℝ × ℝ → ℝ}
    {Lambda u V Ve v w K k C C4 eps eta : ℝ}
    (hu : u < 0) (hu1 : |u| ≤ 1) (hTU : |Elem.uEps eps| ≤ |u|)
    (hv : v ∈ Icc V 0) (hw : w ∈ Icc Ve 0)
    (heps : 0 < eps) (heta : 0 ≤ eta) (hK : 1 ≤ K) (hk : 0 ≤ k) (hC : 1 ≤ C)
    (hsol : IsDoubleNullSolution 3 Lambda D O r phi)
    (hsole : IsDoubleNullSolution 2 Lambda E Oe re phie)
    (hD : ∀ x ∈ Icc V v, (u,x) ∈ D) (hE : ∀ x ∈ Icc Ve w, (u,x) ∈ E)
    (hb : ∀ x ∈ Icc V v, |partialV D (bondiGammabar D r) (u,x)| ≤
      C * |u| ^ ((1 - 1 / (2 * (n : ℝ))) + 1))
    (he : ∀ x ∈ Icc Ve w, |partialV E (bondiGammabar E re) (u,x)| ≤
      C * |u| ^ ((1 - 1 / (2 * (n : ℝ))) + 1))
    (hData : |bondiGammabar E re (u,Ve) - bondiGammabar D r (u,V)| ≤
      C4 * eps * |u| ^ (2-eta))
    (hW : |V| ≤ K * |Elem.uEps eps| ^ (1 / (n : ℝ)))
    (hWe : |Ve| ≤ k * |V|)
    (hcut : eps ≤ BdSmall2.epsBarSup (1 / (2 * (n : ℝ))) ((C * (k+1)) * K)) :
    |bondiGammabar E re (u,w) - bondiGammabar D r (u,v)| ≤
      (C4+1) * eps * |u| ^ (2-eta) := by
  have reg {P : Set (ℝ × ℝ)} {R : ℝ × ℝ → ℝ}
      (hP : UniqueDiffOn ℝ P) (hR : ContDiffOn ℝ 2 R P) :
      ContDiffOn ℝ 1 (bondiGammabar P R) P :=
    contDiffOn_const.mul (Calc.contDiffOn_partialU hP hR)
  have hDec := BdFam.bdDec_of_inputs hw.1 hv.1 (by norm_num : |(1 : ℝ)| ≤ 1)
    (Source.chart_slice_REG hw.1 hsole.2.1 hE (reg hsole.2.1 (hsole.2.2.2.1.of_le (by norm_num))))
    (Source.chart_slice_REG hv.1 hsol.2.1 hD (reg hsol.2.1 (hsol.2.2.2.1.of_le (by norm_num))))
  simp only [one_mul] at hDec
  have heLen : w - Ve ≤ k * |V| := by
    have h : w - Ve ≤ |Ve| := by
      rw [abs_of_nonpos (hw.1.trans hw.2)]
      linarith only [hw.2]
    exact h.trans hWe
  have hbLen : v - V ≤ |V| := by
    rw [abs_of_nonpos (hv.1.trans hv.2)]
    linarith only [hv.2]
  have heInt := (integral_abs_le_length_of_bound hw.1 he).trans
    (mul_le_mul_of_nonneg_right heLen (by positivity))
  have hbInt := (integral_abs_le_length_of_bound hv.1 hb).trans
    (mul_le_mul_of_nonneg_right hbLen (by positivity))
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hAbsorb := gbar_variation_absorb hnR (abs_pos.mpr hu.ne) hu1 hTU hK
    (one_le_mul_of_one_le_of_one_le hC (by linarith only [hk])) heps heta hW hcut
  have h := hDec.trans (add_le_add (add_le_add hData heInt) hbInt)
  nlinarith only [h,hAbsorb]

end CriticalCollapse.Prio10
