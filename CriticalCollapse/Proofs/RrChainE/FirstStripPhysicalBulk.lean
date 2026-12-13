module

public import CriticalCollapse.Proofs.RrChainE.FirstStripPointwiseBulk
public import CriticalCollapse.Proofs.RrChainE.FirstStripPointwiseWidth
public import CriticalCollapse.Proofs.RrChainE.FirstStripChartWeights

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set RiiEps DoubleNull

/-- Graph node RR-64-C1 (RR-63D-64C1 §§2.2–2.5).
On the actual negative first strip, the logarithmic outgoing-radius
bootstrap and the pointwise radius and scalar data yield the drift,
coupling and forcing bounds in the common chart. -/
theorem rr64c1_physicalBulkOfRadiusBounds {n : ℕ} (hn : 4 ≤ n) {Λ eta R M : ℝ}
    (hΛ : Λ < 0) (heta : 0 < eta) (heta₁ : eta ≤ 1)
    (hR₀ : 0 ≤ R) (hM₀ : 0 ≤ M) :
    ∃ L > 0, ∃ U₀ ∈ Ioc (0 : ℝ) 1,
    ∀ {uIn eps : ℝ} {r phi rE : ℝ × ℝ → ℝ},
      0 < eps → eps ≤ 1/16 → uIn < sourceConeCutoff eps → |uIn| ≤ U₀ →
      let c := Elem.b0c n
      let a := c^2
      let ae := (NCData.cEps c eps)^2
      let theta := eta/(40*(n : ℝ))
      let D := firstStripSourceDomain n Λ uIn eps
      ∀ q ∈ D,
        let w := |q.1|
        let y := |q.2|
        let mu := ((1-a)/(1-ae))*y^(2*(n : ℝ)*(ae-a))
        let ru := partialU D r q
        let ruE := partialU D rE q
        let rv := partialV D r q
        let rvE := partialV D rE q
        let delta := Real.log (mu*rvE)-Real.log rv
        let p := partialV D phi q
        let k := partialU D phi q
        let au := ruE/rE q
        let bv := mu*(rvE/rE q)
        let bu := rvE/rE q
        let G := -(1-eps)*((au-ru/r q)*p+(bv-rv/r q)*k)
        let F₂ := -(1-eps)*((bu-rv/r q)*k)
        let F₃ := -(1-eps)*((au*mu⁻¹-ru/r q)*p)
        0 < r q → 0 < rE q → 0 < rv → 0 < rvE →
        (r q)⁻¹ ≤ R*w^(-1 : ℝ) → (rE q)⁻¹ ≤ R*w^(-1 : ℝ) →
        |r q-w/2| ≤ R*w^(a+2) → |ru+1/2| ≤ R*w^2 → |ru| ≤ R →
        |rE q-r q| ≤ R*eps*w^(a+2-theta) → |ruE-ru| ≤ R*eps*w^(2-theta) →
        |rv| ≤ R*(y^(2*(n : ℝ)-1)+w^(a+2)) →
        |delta| ≤ M*eps*(1+Real.log (1/w)) →
        |p| ≤ R*(y^((n : ℝ)-1)*w^(-1/2 : ℝ)+w^(a+1)) →
        |k| ≤ R*w^(-1 : ℝ) →
        (|-au-1/w| ≤ L*w^(a-theta) ∧
         |bv| ≤ L*(y^(2*(n : ℝ)-1)+w^(a+2))/w ∧
         |au*mu⁻¹| ≤ L*w^(-1 : ℝ)) ∧
        (|G| ≤ L*|eps| *(w^(a-theta)*(y^((n : ℝ)-1)*w^(-1/2 : ℝ)+w^(a+1))+
            w^(-2-theta)*(y^(2*(n : ℝ)-1)+w^(a+2))) ∧
         |F₂| ≤ L*|eps| *y^(-2*(n : ℝ)*theta)*
           (y^(2*(n : ℝ)-1)*w^(-2-theta)+w^(a-theta)) ∧
         |F₃| ≤ L*|eps| *y^(-2*(n : ℝ)*theta)*
           (y^((n : ℝ)-1)*w^(-3/2-theta)+w^(a-theta))) := by
  let a₀ := (Elem.b0c n)^2
  let theta₀ := eta/(40*(n : ℝ))
  have ha₀ : 0 ≤ a₀ := sq_nonneg _
  have ha₁ : a₀ < 1 := (Elem.b0Par_c_sq_mem n hn).1.2
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  have ht₀ : 0 < theta₀ := by dsimp [theta₀]; positivity
  have ht₁ : theta₀ ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  obtain ⟨Llog,hLlog,U₀,hU₀,hWidths⟩ := rr64c1_physicalBulkWidth hn hΛ
  let K := 2*a₀/(1-a₀)
  let E := Real.exp (K+2*a₀*Llog)
  let B := Real.exp (M*(1+Real.log 2))
  let A := 1+R+E+E*K*theta₀⁻¹+B+B*M*theta₀⁻¹
  have hK : 0 ≤ K := div_nonneg (by positivity) (sub_nonneg.mpr ha₁.le)
  have hE : 0 < E := Real.exp_pos _
  have hB : 0 < B := Real.exp_pos _
  have hE' : 0 ≤ E*K*theta₀⁻¹ := by positivity
  have hB' : 0 ≤ B*M*theta₀⁻¹ := by positivity
  have hA : 1 ≤ A := by dsimp [A]; linarith only [hR₀,hE,hB,hE',hB']
  have hRA : R ≤ A := by dsimp [A]; linarith only [hE,hB,hE',hB']
  have hEA : E ≤ A := by dsimp [A]; linarith only [hR₀,hB,hE',hB']
  have hEA' : E*K*theta₀⁻¹ ≤ A := by dsimp [A]; linarith only [hR₀,hB,hE,hB']
  have hBA : B ≤ A := by dsimp [A]; linarith only [hR₀,hE,hE',hB']
  have hBA' : B*M*theta₀⁻¹ ≤ A := by dsimp [A]; linarith only [hR₀,hE,hE',hB]
  refine ⟨8*A^6,by positivity,U₀,hU₀,?_⟩
  intro uIn eps r phi rE he he₁ hIn hSmall c a ae theta D q hq
    w y mu ru ruE rv rvE delta p k au bv bu G F₂ F₃
    hr hrE hrv hrvE hR hRE hrApprox hruApprox hru hrDiff hruDiff hrvBound hdelta hp hk
  have he₀ : 0 ≤ eps := he.le
  have heOne : eps ≤ 1 := he₁.trans (by norm_num)
  obtain ⟨hw,hw₁,hy,hyw,hlogW,hlogY⟩ := hWidths he he₁ hIn hSmall q hq
  have hv := Real.rpow_pos_of_pos hy (2*(n : ℝ))
  have hMuPow : ((1-a)/(1-(1-eps)^2*a))*(y^(2*(n : ℝ)))^((1-eps)^2*a-a) = mu := by
    dsimp only [mu]
    rw [← Real.rpow_mul hy.le, show ae = (1-eps)^2*a by dsimp [ae,a,NCData.cEps]; ring]
  have hChartBounds := rr64c1_outgoingChartWeights (a := a) (theta := theta) ha₀ ha₁ he.le heOne
    hv (hyw.trans hw₁) hlogY ht₀ ht₁
  dsimp only at hChartBounds
  rw [hMuPow] at hChartBounds
  obtain ⟨hmu,_,hmuInv,_,hmuDiff⟩ := hChartBounds
  have hExpBounds := rr64c1_bootstrapExpWeights hw he.le heOne hM₀ hlogW ht₀ ht₁ hdelta
  have hChart : mu*rvE = Real.exp delta*rv := by
    dsimp only [delta]
    rw [Real.exp_sub, Real.exp_log (mul_pos hmu hrvE), Real.exp_log hrv]
    field_simp
  refine rr64c1_pointwiseBulk hw hw₁ hy hyw ha₀ ha₁.le ht₀.le ht₁ hA ⟨he.le,heOne⟩
    hr hrE (hR.trans ?_) (hRE.trans ?_) (hrApprox.trans ?_) (hruApprox.trans ?_)
    (hru.trans hRA) (hrDiff.trans ?_) (hruDiff.trans ?_) (hrvBound.trans ?_)
    (hExpBounds.1.trans hBA) (hExpBounds.2.2.trans ?_) (?_) (hmuDiff.trans ?_)
    hmu hChart (hp.trans ?_) (hk.trans ?_)
  · gcongr
  · gcongr
  · gcongr
  · gcongr
  · gcongr
  · gcongr
  · gcongr
  · change B*M*eps*theta₀⁻¹*w^(-theta) ≤ A*eps*w^(-theta)
    rw [mul_right_comm (B*M) eps theta₀⁻¹]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBA' he.le) (by positivity)
  · rw [abs_of_pos (inv_pos.mpr hmu)]
    exact hmuInv.trans hEA
  · change E*K*eps*theta₀⁻¹*(y^(2*(n : ℝ)))^(-theta) ≤
      A*eps*(y^(2*(n : ℝ)))^(-theta)
    rw [mul_right_comm (E*K) eps theta₀⁻¹]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hEA' he.le) (by positivity)
  · gcongr
  · gcongr

end CriticalCollapse.RrChainE
