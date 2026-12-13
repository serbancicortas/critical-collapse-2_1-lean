module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripIncomingScalar
public import CriticalCollapse.Proofs.EpsChainB.FirstStripOutgoingScalar
public import CriticalCollapse.Proofs.EpsChainB.FirstStripPhysicalScalarTrace

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set MeasureTheory NCData

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR64B-CLOSE §§4.1–4.2: the three B1 scalar rows on the literal first-strip
power image follow with one coefficient from the primitive physical solution,
the physical curve data, the C0 radius bounds and the A1/approximate-scalar
inputs. Every transport and comparison uses the same radius and scalar. -/
theorem firstStripPower_scalarBounds_uniform
    (c Λ A F G M : ℝ) (hc1 : c^2 < 1) (hΛ : Λ < 0)
    (hA : 0 ≤ A) (hF : 0 ≤ F) (hG : 0 ≤ G) (hM : 0 ≤ M) :
    ∃ B > 0, ∀ eps ∈ Icc (0:ℝ) 1,
      let ce := cEps c eps
      let a := ce^2
      let m := 1/(2*(1-a))
      let δ := 2+(4*m-1)/(8*m^2)
      3/4 ≤ a → ∀ uIn uE : ℝ,
      -1 ≤ uIn → uIn < uE → uE < 0 → ∀ Ω r φ : ℝ × ℝ → ℝ,
      let D := {z : ℝ × ℝ | z ∈ regionIIEps uIn uE c Λ eps ∧ z.2 ≤ vCurveEps c Λ eps uE}
      let chart := fun z : ℝ × ℝ => (z.1,negativePowerChart (1-a) z.2)
      let E := chart '' D
      let w := fun z : ℝ × ℝ => (z.1,negativePowerChart (1-a)⁻¹ z.2)
      let R := r ∘ w
      let Φ := φ ∘ w
      let curve := fun u => negativePowerChart (1-a) (vCurveEps c Λ eps u)
      IsDoubleNullSolution 2 Λ D Ω r φ →
      (∀ u ∈ Icc uIn uE,
        let v := vCurveEps c Λ eps u
        r (u,v) ≤ |u| ∧
        |partialU D φ (u,v)-(ce/(|u|))*(1-Real.sqrt (v/u))| ≤
          A*|u|^(1-a*(a+1)+(a+1)/2) ∧
        |partialV D φ (u,v)-ce/(|v|+Real.sqrt (u*v))| ≤ A*|u|^(1-a*(a+1))) →
      (∀ q ∈ E, |q.1|/4 ≤ R q ∧ R q ≤ |q.1| ∧
        |R q-|q.1|/2| ≤ M*|q.1|^(a+2) ∧ |partialU E R q| ≤ 1 ∧
        |partialV E R q| ≤ M*(|q.1|^(a+2)+|q.2|^(2*m-1))) →
      ∀ Φa : ℝ × ℝ → ℝ, ContinuousOn (partialV E Φa) E →
      (∀ q ∈ E, |partialV E Φa q| ≤ G*(|q.2|^(m-1)*|q.1|^(-(1/2):ℝ))) →
      (∀ q ∈ E, (∫ V in curve q.1..q.2,
        (partialV E Φ (q.1,V)-partialV E Φa (q.1,V))^2) ≤ F*|q.1|^δ) →
      ∀ q ∈ E, |partialU E Φ q-ce/(|q.1|)| ≤ B*|q.1|^(1-a*(a+1)) ∧
        |partialV E Φ q| ≤ B*(|q.2|^(m-1)*|q.1|^(-(1/2):ℝ)+|q.1|^(a+1)) ∧
        |partialU E (partialV E Φ) q| ≤
          B*(|q.2|^(m-1)*|q.1|^(-(3/2):ℝ)+|q.1|^a) := by
  obtain ⟨T,hT,HT⟩ := firstStripPower_physicalScalarTrace_uniform c Λ A hc1 hΛ hA
  obtain ⟨P,hP,HP⟩ := firstStripPower_incomingScalar_uniform c Λ F G M T hΛ hF hG hM hT.le
  obtain ⟨Q,hQ,HQ⟩ := firstStripPower_outgoingScalar_uniform c Λ M (1+P) T hΛ hM
    (by positivity) hT.le
  let J := max 1 M
  obtain ⟨N,hN,HN⟩ := firstStripPower_mixedScalar_uniform c Λ J P Q hΛ
    (zero_le_one.trans (le_max_left _ _)) hP.le hQ.le
  let B := P+Q+N
  have hB : 0 < B := by dsimp [B]; linarith
  refine ⟨B,hB,?_⟩
  intro eps heps ce a m δ ha uIn uE huIn hu huE Ω r φ D chart E w R Φ curve hsol htrace
    hR Φa hΦa happrox hflux q hq
  have hce : |ce| ≤ |c| := by
    change |(1-eps)*c| ≤ |c|
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr heps.2)]
    exact mul_le_of_le_one_left (abs_nonneg c) (by linarith [heps.1])
  have hcabs : |c| ≤ 1 := abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  have hce1 := hce.trans hcabs
  have ha1 : a < 1 := by
    have hac : a ≤ c^2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg ce) (abs_nonneg c)).mpr hce
    exact hac.trans_lt hc1
  have hcn : cEps c eps ≠ 0 := by
    intro hz
    have : (3/4:ℝ) ≤ 0 := by simpa [a,ce,hz] using ha
    norm_num at this
  have hD (z : ℝ × ℝ) (hz : z ∈ D) : z.2 < 0 :=
    hz.2.trans_lt (vCurveEps_neg c Λ eps uE hΛ hcn huE)
  let O := fun z => Ω (w z)/((1-a)*(-(w z).2)^((1-a)-1))
  have hE : IsDoubleNullSolution 2 Λ E O R Φ :=
    (negativePowerChart_solution_iff (sub_pos.mpr ha1) hD 2).mpr hsol
  have hbounds (u : ℝ) (h : u ∈ Icc uIn uE) := HT eps heps ha uIn uE huIn huE Ω r φ hsol htrace u h
  have hProw := HP eps ha ha1 uIn uE huIn hu huE O R Φ Φa hE hΦa
    (fun z hz => ⟨(hR z hz).1,(hR z hz).2.1,(hR z hz).2.2.1,(hR z hz).2.2.2.1⟩)
    happrox hflux (fun u h => (hbounds u h).1)
  have hα : a*(a+1) ≤ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha1.le) (show 0 ≤ a+2 by linarith)]
  have hQrow := HQ eps ha ha1 uIn uE huIn huE O R Φ hE (by
    intro z hz
    have hzD := hz
    rw [firstStripPower_eq_realFirstStrip hΛ hcn ha1 huE] at hzD
    have hz0 := hzD.2.1.trans_lt huE
    have hz1 : |z.1| ≤ 1 := by rw [abs_of_neg hz0]; linarith [hzD.1]
    exact ⟨(hR z hz).1,(hR z hz).2.2.2.2,
      RiiOwnerB.duPhi_bound_of_asymptotic (abs_pos.mpr hz0.ne) hz1 hce1 hα hP.le
        (hProw z hz)⟩)
    (fun u h => (hbounds u h).2)
  have hNrow := HN eps ha ha1 uIn uE huIn huE O R Φ hE (by
    intro z hz
    exact ⟨(hR z hz).1,(hR z hz).2.2.2.1.trans (le_max_left _ _),
      (hR z hz).2.2.2.2.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),
      hProw z hz,hQrow z hz⟩)
  exact ⟨(hProw q hq).trans (mul_le_mul_of_nonneg_right
      (by dsimp [B]; linarith) (by positivity)),
    (hQrow q hq).trans (mul_le_mul_of_nonneg_right
      (by dsimp [B]; linarith) (by positivity)),
    (hNrow q hq).trans (mul_le_mul_of_nonneg_right
      (by dsimp [B]; linarith) (by positivity))⟩

end CriticalCollapse.EpsChainB
