module

public import CriticalCollapse.Proofs.RiiOwnerB.AuditOutgoingLapseIntegral
public import CriticalCollapse.Proofs.RiiOwnerB.FirstScalarExtension
public import CriticalCollapse.Proofs.RiiOwnerB.LapseTransport

@[expose] public section

namespace CriticalCollapse.RiiOwnerB.AuditFix

open Set MeasureTheory DoubleNull

/-- Graph node P:main-proposition-region-ii#lapse-first-derivative-V
(arXiv v1 L.1780–1781): the actual outgoing lapse trace vanishes at the
excluded vertex and its actual moving integral is dominated by an
integrable negative power. The resulting extension is jointly continuous
on the entire closed source strip. -/
theorem outgoingLapse_continuous_extension {n : ℕ} (hn : 4 ≤ n)
    {c Λ uIn C A B T : ℝ}
    (hc : c^2 = (2*(n:ℝ)-1)/(2*n)) (hΛ : Λ < 0)
    (huIn : uIn ∈ Ico (-1:ℝ) 0) (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B) (hT : 0 ≤ T)
    {O R Φ O₀ A₀ B₀ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ (regionIIV n c Λ uIn) O R Φ)
    (hO₀ : ContinuousOn O₀ (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (hA₀ : ContinuousOn A₀ (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (hB₀ : ContinuousOn B₀ (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (eO : EqOn O₀ O (regionIIV n c Λ uIn))
    (eA : EqOn A₀ (partialU (regionIIV n c Λ uIn) Φ) (regionIIV n c Λ uIn))
    (eB : EqOn B₀ (partialV (regionIIV n c Λ uIn) Φ) (regionIIV n c Λ uIn))
    (hO : ∀ p ∈ regionIIV n c Λ uIn, |O p| ≤ C*|p.1|^(c^2))
    (hpu : ∀ p ∈ regionIIV n c Λ uIn, |partialU (regionIIV n c Λ uIn) Φ p| ≤ A*|p.1|^(-1:ℝ))
    (hpv : ∀ p ∈ regionIIV n c Λ uIn, |partialV (regionIIV n c Λ uIn) Φ p| ≤
      B*(|p.2|^((n:ℝ)-1)*|p.1|^(-(1/2):ℝ)+|p.1|^(c^2+1)))
    (htrace : ∀ p ∈ regionIIV n c Λ uIn,
      |partialV (regionIIV n c Λ uIn) (fun q => Real.log (O q))
        (uCurve c Λ (-|p.2|^(2*n)),p.2)| ≤ T*
        (|uCurve c Λ (-|p.2|^(2*n))|^(c^2+1)+|p.2|^((n:ℝ)-1)*
          |uCurve c Λ (-|p.2|^(2*n))|^(-(1/2):ℝ))) :
    ∃ L₀ : ℝ × ℝ → ℝ, ContinuousOn L₀ (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
      EqOn L₀ (partialV (regionIIV n c Λ uIn) (fun q => Real.log (O q))) (regionIIV n c Λ uIn) := by
  let P := regionIIV n c Λ uIn
  let Q := P ∪ coneC0Minus uIn
  let a : ℝ → ℝ := fun V => uCurve c Λ (-|V|^(2*n))
  let ℓ : ℝ × ℝ → ℝ := fun p => Real.log (O p)
  have ha := matching_endpoint_continuous hn hc hΛ
  have ha0 : a 0 = 0 := ha.2.1
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have heq : 2-alphaC c = (6*(n:ℝ)-1)/(4*(n:ℝ)^2) := by
    dsimp [alphaC]
    rw [hc]
    field_simp
    ring
  have hex := secondScalar_majorant_exponents (n:ℝ) hnR
  dsimp only at hex
  rw [← hc,← heq] at hex
  obtain ⟨K,hK,HK⟩ := regionII_monomial_bounded hn hc hΛ
    (a := (-(3/4):ℝ)) (b := (n:ℝ)-1) (by linarith) (by nlinarith [hex.2.2.2.1])
  have hneg (p : ℝ × ℝ) (hp : p ∈ P) : p.1 < 0 ∧ p.2 < 0 := by
    have H := (SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp
    exact ⟨H.2.1,H.2.2.2⟩
  have hX (p : ℝ × ℝ) (hp : p ∈ P) : 0 < |p.1| ∧ |p.1| ≤ 1 := by
    have H := (SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp
    refine ⟨abs_pos.mpr H.2.1.ne,?_⟩
    rw [abs_of_neg H.2.1]
    linarith [huIn.1,H.1]
  have hPQ : Q ∩ {p | p.2 < 0} = P := by
    ext p
    constructor
    · rintro ⟨hp | hp,hV⟩
      · exact hp
      · exact False.elim ((not_lt_of_ge hp.2.2.ge) hV)
    · exact fun hp => ⟨Or.inl hp,(hneg p hp).2⟩
  have hQneg (p : ℝ × ℝ) (hp : p ∈ Q) : p.2 ≤ 0 := by
    rcases hp with hp | hp
    · exact (hneg p hp).2.le
    · exact hp.2.2.le
  have hmap : MapsTo (fun p : ℝ × ℝ => (a p.2,p.2)) P P := by
    intro p hp
    have H := regionIIV_horizontal hn hc hΛ hp
    exact H.2 _ ⟨H.1,le_rfl⟩
  have hℓ : ContDiffOn ℝ 2 ℓ P := hsol.2.2.1.log (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')
  let trace : ℝ × ℝ → ℝ := fun p => partialV P ℓ (a p.2,p.2)
  have htraceC : ContinuousOn trace (Q ∩ {p | p.2 < 0}) := by
    rw [hPQ]
    exact (contDiffOn_partialV (n := 1) hℓ hsol.2.1).continuousOn.comp
      ((ha.1.comp continuous_snd).prodMk continuous_snd).continuousOn hmap
  let maj : ℝ × ℝ → ℝ := fun p => T*(1+K)*|a p.2|^(1/4:ℝ)
  have hmaj : ContinuousOn maj Q :=
    (((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/4)).comp
      (ha.1.comp continuous_snd).abs).const_mul (T*(1+K))).continuousOn
  obtain ⟨T₀,hT₀,eT₀,_⟩ := vanishing_trace_extension_of_majorant hQneg htraceC hmaj (by
    intro p hp hV
    dsimp only [maj]
    rw [hV,ha0]
    norm_num) (by
    intro p hp hV
    have hpP : p ∈ P := by rw [← hPQ]; exact ⟨hp,hV⟩
    have ht := hmap hpP
    have hx := hX (a p.2,p.2) ht
    have H₁ := Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 (by nlinarith [sq_nonneg c] : (1/4:ℝ) ≤ c^2+1)
    have H₂ := mul_le_mul_of_nonneg_right (HK uIn huIn (a p.2,p.2) (Or.inl ht))
      (by positivity : 0 ≤ |a p.2|^(1/4:ℝ))
    have he : (|p.2|^((n:ℝ)-1)*|a p.2|^(-(3/4):ℝ))*|a p.2|^(1/4:ℝ) =
        |p.2|^((n:ℝ)-1)*|a p.2|^(-(1/2):ℝ) := by
      rw [mul_assoc,← Real.rpow_add hx.1]; norm_num
    rw [he] at H₂
    exact (htrace p hpP).trans (by dsimp [maj]; nlinarith only [mul_le_mul_of_nonneg_left (add_le_add H₁ H₂) hT]))
  let g : ℝ × ℝ → ℝ := fun p => Λ/2*O₀ p-A₀ p*B₀ p
  let G := |Λ|/2*C+A*B
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hg : ContinuousOn g Q := (hO₀.const_mul (Λ/2)).sub (hA₀.mul hB₀)
  have eg (p : ℝ × ℝ) (hp : p ∈ P) : g p = Λ/2*O p-partialU P Φ p*partialV P Φ p := by
    dsimp [g]
    rw [eO hp,eA hp,eB hp]
  have hbP (p : ℝ × ℝ) (hp : p ∈ P) : |g p| ≤ G*(1+K)*|p.1|^(-(3/4):ℝ) := by
    have hx := hX p hp
    have H := outgoing_lapse_pointwise_majorant (Λ := Λ) hx.1 (abs_nonneg p.2) hC hA (hO p hp) (hpu p hp) (hpv p hp)
    have H₁ := Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 (by nlinarith [sq_nonneg c] : (-(3/4):ℝ) ≤ c^2)
    have H₂ := mul_le_mul_of_nonneg_right (HK uIn huIn p (Or.inl hp))
      (by positivity : 0 ≤ |p.1|^(-(3/4):ℝ))
    have he : (|p.2|^((n:ℝ)-1)*|p.1|^(-(3/4):ℝ))*|p.1|^(-(3/4):ℝ) =
        |p.2|^((n:ℝ)-1)*|p.1|^(-(3/2):ℝ) := by
      rw [mul_assoc,← Real.rpow_add hx.1]; norm_num
    rw [he] at H₂
    rw [eg p hp]
    exact H.trans ((mul_le_mul_of_nonneg_left (add_le_add H₁ H₂) hG).trans_eq (by ring))
  have hxQ (p : ℝ × ℝ) (hp : p ∈ Q) : |p.1| ≠ 0 := by
    rcases hp with hp | hp
    · exact (hX p hp).1.ne'
    · exact (abs_pos.mpr hp.2.1.ne).ne'
  have hweight : ContinuousOn (fun p : ℝ × ℝ => G*(1+K)*|p.1|^(-(3/4):ℝ)) Q :=
    (continuous_fst.abs.continuousOn.rpow_const (fun p hp => Or.inl (hxQ p hp))).const_mul _
  have hbQ := regionII_boundary_le hn hc hΛ hg.abs hweight hbP
  have hbi : IntegrableOn (fun t : ℝ => G*(1+K)*|t|^(-(3/4):ℝ)) (Ioo uIn 0) := by
    have hi : IntervalIntegrable (fun t : ℝ => (-t)^(-(3/4):ℝ)) volume uIn 0 := by
      rw [IntervalIntegrable.iff_comp_neg]
      simpa only [neg_neg,neg_zero] using
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ) < -(3/4)) :
          IntervalIntegrable (fun t : ℝ => t^(-(3/4):ℝ)) volume (-uIn) 0)
    have hi' := (intervalIntegrable_iff_integrableOn_Ioo_of_le huIn.2.le).1 hi
    apply (hi'.const_mul (G*(1+K))).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [abs_of_neg ht.2]
  have hI := regionII_moving_integral_continuous hn hc hΛ hg
    (fun p hp => by simpa only [Real.norm_eq_abs] using hbQ p hp) hbi
  refine ⟨fun p => T₀ p-∫ t in p.1..a p.2, g (t,p.2),hT₀.sub hI,?_⟩
  intro p hp
  have hs := regionIIV_horizontal hn hc hΛ hp
  have hform := lapse_partialV_integral hsol hs.1 hs.2
  change T₀ p-_ = _
  rw [eT₀ (by rw [hPQ]; exact hp)]
  have heI : (∫ t in p.1..a p.2, g (t,p.2)) =
      ∫ t in p.1..a p.2, Λ/2*O (t,p.2)-partialU P Φ (t,p.2)*partialV P Φ (t,p.2) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hs.1] at ht
    exact eg _ (hs.2 t ht)
  rw [heI]
  rw [intervalIntegral.integral_symm] at hform
  dsimp only [trace,ℓ] at *
  linarith only [hform]

end CriticalCollapse.RiiOwnerB.AuditFix
