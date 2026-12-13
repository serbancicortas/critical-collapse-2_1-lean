module

public import CriticalCollapse.Proofs.RiiOwnerB.VanishingTrace
public import CriticalCollapse.Proofs.RiiOwnerC.MonomialComparison
public import CriticalCollapse.Proofs.RiiOwnerB.SourceMajorants

@[expose] public section

namespace CriticalCollapse.B0ChainARecovery.Prio2

open Set DoubleNull

/-- Graph node P:main-proposition-region-ii#lapse-second-derivatives
(arXiv v1 L.1814--1759): the proved matching trace bound has a strictly
positive corner exponent for every n at least four, hence its extension
by zero is jointly continuous along C0-minus. -/
theorem lapseSecond_trace_extension {n : ℕ} (hn : 4 ≤ n) {c Λ uIn T : ℝ}
    (hc : c^2 = (2*(n:ℝ)-1)/(2*n)) (hΛ : Λ < 0)
    (hu : uIn ∈ Ico (-1:ℝ) 0) (hT : 0 ≤ T)
    {O R Φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ (regionIIV n c Λ uIn) O R Φ)
    (htrace : ∀ p ∈ regionIIV n c Λ uIn,
      |partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn)
        (fun q => Real.log (O q))) (uCurve c Λ (-|p.2|^(2*n)),p.2)| ≤
        T*|p.2|^((n:ℝ)-2)*|uCurve c Λ (-|p.2|^(2*n))|^(-1/2:ℝ)) :
    ∃ T₀ : ℝ × ℝ → ℝ,
      ContinuousOn T₀ (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
      EqOn T₀ (fun p => partialV (regionIIV n c Λ uIn)
        (partialV (regionIIV n c Λ uIn) (fun q => Real.log (O q)))
          (uCurve c Λ (-|p.2|^(2*n)),p.2)) (regionIIV n c Λ uIn) ∧
      ∀ p ∈ coneC0Minus uIn, T₀ p = 0 := by
  let P := regionIIV n c Λ uIn
  let Q := P ∪ coneC0Minus uIn
  let a : ℝ → ℝ := fun V => uCurve c Λ (-|V|^(2*n))
  let ℓ : ℝ × ℝ → ℝ := fun p => Real.log (O p)
  let β := (6*(n:ℝ)-1)/(4*(n:ℝ)^2)
  let e := ((n:ℝ)-2)*β-1/2
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have he : 0 < e := by
    dsimp [e,β]
    apply sub_pos.mpr
    rw [← mul_div_assoc,lt_div_iff₀ (by positivity : 0 < 4*(n:ℝ)^2)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ (n:ℝ)-4) (by linarith : 0 ≤ 4*(n:ℝ)+3)]
  obtain ⟨K,hK,HK⟩ := RiiOwnerC.regionII_monomial_geometry n hn Λ hΛ
  have ha := RiiOwnerB.matching_endpoint_continuous hn hc hΛ
  have ha0 : a 0 = 0 := ha.2.1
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
  have hmap : MapsTo (fun p : ℝ × ℝ => (a p.2,p.2)) P P := by
    intro p hp
    have H := RiiOwnerB.regionIIV_horizontal hn hc hΛ hp
    exact H.2 _ ⟨H.1,le_rfl⟩
  have hℓ : ContDiffOn ℝ 3 ℓ P := hsol.2.2.1.log (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')
  have hjet : ContinuousOn (partialV P (partialV P ℓ)) P :=
    (contDiffOn_partialV (n := 1) (contDiffOn_partialV (n := 2) hℓ hsol.2.1) hsol.2.1).continuousOn
  let trace : ℝ × ℝ → ℝ := fun p => partialV P (partialV P ℓ) (a p.2,p.2)
  have htraceC : ContinuousOn trace (Q ∩ {p | p.2 < 0}) := by
    rw [hPQ]
    exact hjet.comp ((ha.1.comp continuous_snd).prodMk continuous_snd).continuousOn hmap
  let M : ℝ × ℝ → ℝ := fun p => T*K^((n:ℝ)-2)*|a p.2|^e
  have hM : ContinuousOn M Q :=
    (((Real.continuous_rpow_const he.le).comp (ha.1.comp continuous_snd).abs).const_mul _).continuousOn
  obtain ⟨T0,hT0,eT0,zT0⟩ := RiiOwnerB.vanishing_trace_extension_of_majorant hQneg htraceC hM (by
    intro p hp hV
    dsimp only [M]
    rw [hV,ha0]
    simp only [abs_zero,Real.zero_rpow he.ne',mul_zero]) (by
    intro p hp hV
    have hpP : p ∈ P := by rw [← hPQ]; exact ⟨hp,hV⟩
    obtain ⟨_,_,hy,hm,_,hcurve⟩ := HK c hc uIn hu p hpP
    have H := RiiOwnerB.source_monomial_majorant hm hy.le hK.le
      (a := (-1/2:ℝ)) (b := (n:ℝ)-2) (by linarith) hcurve
    have H' := mul_le_mul_of_nonneg_left H hT
    have heq : (-1/2:ℝ)+((n:ℝ)-2)*β = e := by dsimp [e]; ring
    change T*(|p.2|^((n:ℝ)-2)*|a p.2|^(-1/2:ℝ)) ≤
      T*(K^((n:ℝ)-2)*|a p.2|^((-1/2:ℝ)+((n:ℝ)-2)*β)) at H'
    rw [heq] at H'
    exact (htrace p hpP).trans (by dsimp [M]; nlinarith only [H']))
  refine ⟨T0,hT0,?_,?_⟩
  · intro p hp
    exact eT0 (by rw [hPQ]; exact hp)
  · intro p hp
    exact zT0 p (Or.inr hp) hp.2.2

end CriticalCollapse.B0ChainARecovery.Prio2
