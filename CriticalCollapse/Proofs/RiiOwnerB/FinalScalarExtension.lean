module

public import CriticalCollapse.Proofs.RiiOwnerB.ScalarThirdWave
public import CriticalCollapse.Proofs.RiiOwnerB.OutgoingSecondChart
public import CriticalCollapse.Proofs.RiiOwnerB.VanishingTrace
public import CriticalCollapse.Proofs.RiiOwnerB.SourceTransport

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set DoubleNull

/-- Graph node P:main-proposition-region-ii#dV2-phi (arXiv v1 L.1799–1804):
the actual vanishing weighted trace and extended I2 construct the scalar
second derivative's joint extension; the differentiated source wave then
constructs the mixed derivative's extension. -/
theorem finalScalar_continuous_extensions {n : ℕ} (hn : 4 ≤ n)
    {c Λ uIn T : ℝ} (hc : c^2 = (2*(n:ℝ)-1)/(2*n)) (hΛ : Λ < 0) (hT : 0 ≤ T)
    {O R Φ R₀ U₀ V₀ UV₀ VV₀ A₀ B₀ H₀ I₀ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ (regionIIV n c Λ uIn) O R Φ)
    (hR : ContinuousOn R₀ (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (hU : ContinuousOn U₀ (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (hV : ContinuousOn V₀ (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (hUV : ContinuousOn UV₀ (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (hVV : ContinuousOn VV₀ (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (hA : ContinuousOn A₀ (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (hB : ContinuousOn B₀ (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (hH : ContinuousOn H₀ (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (hI : ContinuousOn I₀ (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (hRpos : ∀ p ∈ regionIIV n c Λ uIn ∪ coneC0Minus uIn, 0 < R₀ p)
    (eR : EqOn R₀ R (regionIIV n c Λ uIn))
    (eU : EqOn U₀ (partialU (regionIIV n c Λ uIn) R) (regionIIV n c Λ uIn))
    (eV : EqOn V₀ (partialV (regionIIV n c Λ uIn) R) (regionIIV n c Λ uIn))
    (eUV : EqOn UV₀ (partialU (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) R)) (regionIIV n c Λ uIn))
    (eVV : EqOn VV₀ (partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) R)) (regionIIV n c Λ uIn))
    (eA : EqOn A₀ (partialU (regionIIV n c Λ uIn) Φ) (regionIIV n c Λ uIn))
    (eB : EqOn B₀ (partialV (regionIIV n c Λ uIn) Φ) (regionIIV n c Λ uIn))
    (eH : EqOn H₀ (partialU (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) Φ)) (regionIIV n c Λ uIn))
    (eI : EqOn I₀ (fun p => ∫ t in uCurve c Λ (-|p.2|^(2*n))..p.1,
      partialV (regionIIV n c Λ uIn) (fun q => (1/(2*Real.sqrt (R q)))*
        partialV (regionIIV n c Λ uIn) R q*partialU (regionIIV n c Λ uIn) Φ q) (t,p.2)) (regionIIV n c Λ uIn))
    (htrace : ∀ p ∈ regionIIV n c Λ uIn,
      |partialV (regionIIV n c Λ uIn) (fun q => Real.sqrt (R q)*partialV (regionIIV n c Λ uIn) Φ q)
        (uCurve c Λ (-|p.2|^(2*n)),p.2)| ≤ T*|p.2|^((n:ℝ)-2)) :
    ∃ T₀ S₀ M₀ : ℝ × ℝ → ℝ,
      ContinuousOn T₀ (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
      EqOn T₀ (fun p => partialV (regionIIV n c Λ uIn)
        (fun q => Real.sqrt (R q)*partialV (regionIIV n c Λ uIn) Φ q)
          (uCurve c Λ (-|p.2|^(2*n)),p.2)) (regionIIV n c Λ uIn) ∧
      (∀ p ∈ coneC0Minus uIn, T₀ p = 0) ∧
      ContinuousOn S₀ (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
      EqOn S₀ (partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) Φ)) (regionIIV n c Λ uIn) ∧
      ContinuousOn M₀ (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
      EqOn M₀ (partialU (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) Φ))) (regionIIV n c Λ uIn) := by
  let P := regionIIV n c Λ uIn
  let Q := P ∪ coneC0Minus uIn
  let a : ℝ → ℝ := fun V => uCurve c Λ (-|V|^(2*n))
  let F : ℝ × ℝ → ℝ := fun p => Real.sqrt (R p)*partialV P Φ p
  let trace : ℝ × ℝ → ℝ := fun p => partialV P F (a p.2,p.2)
  have ha := matching_endpoint_continuous hn hc hΛ
  have hcal := regionIIV_calculus hn hc hΛ (uIn := uIn)
  have hneg (p : ℝ × ℝ) (hp : p ∈ P) : p.2 < 0 :=
    ((SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp).2.2.2
  have hPQ : Q ∩ {p | p.2 < 0} = P := by
    ext p
    constructor
    · rintro ⟨hp | hp,hV⟩
      · exact hp
      · exact False.elim ((not_lt_of_ge hp.2.2.ge) hV)
    · exact fun hp => ⟨Or.inl hp,hneg p hp⟩
  have hQneg (p : ℝ × ℝ) (hp : p ∈ Q) : p.2 ≤ 0 := by
    rcases hp with hp | hp
    · exact (hneg p hp).le
    · exact hp.2.2.le
  have hrad (p : ℝ × ℝ) (hp : p ∈ P) : 0 < R p := eR hp ▸ hRpos p (Or.inl hp)
  have hF : ContDiffOn ℝ 2 F P :=
    ((hsol.2.2.2.1.of_le (by norm_num)).sqrt (fun p hp => (hrad p hp).ne')).mul
      (contDiffOn_partialV hsol.2.2.2.2.1 hsol.2.1)
  have htC : ContinuousOn trace (Q ∩ {p | p.2 < 0}) := by
    rw [hPQ]
    apply (contDiffOn_partialV (n := 1) hF hsol.2.1).continuousOn.comp
      ((ha.1.comp continuous_snd).prodMk continuous_snd).continuousOn
    intro p hp
    have H := regionIIV_horizontal hn hc hΛ hp
    exact H.2 _ ⟨H.1,le_rfl⟩
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨T₀,hT₀,eT₀,zT₀⟩ := vanishing_trace_extension hT (by linarith : 0 < (n:ℝ)-2)
    hQneg htC (by intro p hp hV; apply htrace p; change p ∈ P; rw [← hPQ]; exact ⟨hp,hV⟩)
  have hsol2 : IsDoubleNullSolution 2 Λ P O R Φ :=
    ⟨by norm_num,hsol.2.1,hsol.2.2.1.of_le (by norm_num),hsol.2.2.2.1.of_le (by norm_num),
      hsol.2.2.2.2.1.of_le (by norm_num),hsol.2.2.2.2.2⟩
  let S₀ : ℝ × ℝ → ℝ := fun p =>
    (T₀ p-I₀ p-V₀ p/(2*Real.sqrt (R₀ p))*B₀ p)/Real.sqrt (R₀ p)
  have hS₀ : ContinuousOn S₀ Q := ((hT₀.sub hI).sub
    ((hV.div (hR.sqrt.const_mul 2) (fun p hp => (mul_pos (by norm_num) (Real.sqrt_pos.mpr (hRpos p hp))).ne')).mul hB)).div
      hR.sqrt (fun p hp => (Real.sqrt_pos.mpr (hRpos p hp)).ne')
  have eS₀ : EqOn S₀ (partialV P (partialV P Φ)) P := by
    intro p hp
    have H := regionII_scalarSecond_integral hn hc hΛ O R Φ hsol hrad hp
    have Hexp := weightedSecond_scalar_expansion hsol2 hp (hrad p hp)
    change (_-_-_)/Real.sqrt (R₀ p) = _
    rw [eT₀ (by rw [hPQ]; exact hp),eI hp,eR hp,eV hp,eB hp]
    apply (div_eq_iff (Real.sqrt_pos.mpr (hrad p hp)).ne').2
    dsimp only [trace,F,a] at *
    nlinarith only [H,Hexp]
  obtain ⟨M₀,hM₀,eM₀⟩ := scalarThird_mixed_extension hsol hcal.2 subset_union_left
    hR hU hV hUV hVV hA hB hH hS₀ hRpos eR eU eV eUV eVV eA eB eH eS₀
  exact ⟨T₀,S₀,M₀,hT₀,(by intro p hp; exact eT₀ (by rw [hPQ]; exact hp)),
    (fun p hp => zT₀ p (Or.inr hp) hp.2.2),hS₀,eS₀,hM₀,eM₀⟩

end CriticalCollapse.RiiOwnerB
