module

public import CriticalCollapse.Proofs.BnChainE.CornerSource
public import CriticalCollapse.Proofs.BnChainE.ShiftedCentre
public import CriticalCollapse.Proofs.BnChainE.FixedNearWidth

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Filter Topology BnChainD Bnc181 GtCt14

/-- Graph node BND-NC, the complete moving near-strip analytic
assembly. Actual logarithmic centre
data supply the lower comparison. The full BNC09-06 conclusion
supplies the upper corner, including its radius C3 and unshifted
left clauses. The closed strip is joined and converted to the exact
fifteen-component W error. No near-strip convergence is assumed.
The displayed width depends only on the fixed reference datum, never
on the sequence. Source BN-05/BND-EXT instantiation is still required
for graph-node closure. -/
theorem bndNc_full_near_strip
    {a c H σ d δL η Λ q ε₀ : ℝ} {cn Xn εn : ℕ → ℝ}
    {Ω r φ : ℕ → ℝ × ℝ → ℝ} {Ω₀ r₀ φ₀ Ωe re φe : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hσ : 0 < σ) (hd : 0 < d)
    (hδL : 0 < δL) (hη : 0 < η) (hε₀ : 0 < ε₀)
    (hc : c=Elem.uEps ε₀) (hcn : ∀ n, cn n=Elem.uEps (εn n))
    (hε : Tendsto εn atTop (𝓝 ε₀))
    (ha : a ≤ c-max d η) (hH : c+η ≤ H)
    (han : ∀ n, a ≤ cn n-max d η) (hHn : ∀ n, cn n+η ≤ Xn n)
    (hB : ∀ n, IsDoubleNullSolution 3 Λ (bnc04Domain a (cn n) (Xn n)) (Ω n) (r n) (φ n))
    (hr : ∀ n, ∀ p ∈ bnc04Domain a (cn n) (Xn n), p ∉ centerLine → 0 < r n p)
    (hcentre : ∀ n t, (t,t) ∈ bnc04Domain a (cn n) (Xn n) →
      r n (t,t)=0 ∧ partialV (bnc04Domain a (cn n) (Xn n)) (r n) (t,t)=1/2 ∧
        Ω n (t,t)=1 ∧ φ n (t,t)=(1-εn n)*(-q*Real.log (-t)))
    (hB₀ : IsDoubleNullSolution 3 Λ (bnc04Domain a c H) Ω₀ r₀ φ₀)
    (hBe : IsDoubleNullSolution 3 Λ (bnc04Domain (a-σ) c H) Ωe re φe)
    (hre : ∀ p ∈ bnc04Domain (a-σ) c H, p ∉ centerLine → 0 < re p)
    (hce : ∀ t, (t,t) ∈ bnc04Domain (a-σ) c H →
      re (t,t)=0 ∧ partialV (bnc04Domain (a-σ) c H) re (t,t)=1/2 ∧
        Ωe (t,t)=1 ∧ φe (t,t)=(1-ε₀)*(-q*Real.log (-t)))
    (heq : EqOn Ω₀ Ωe (bnc04Domain a c H) ∧
      EqOn r₀ re (bnc04Domain a c H) ∧ EqOn φ₀ φe (bnc04Domain a c H))
    (hBnc0906 :
      (UniformJetLimit 2 (bndNcWindow d (min δL η) η)
        (fun n => Ω n ∘ bnc0906Translate (cn n)) (Ω₀ ∘ bnc0906Translate c) ∧
       UniformJetLimit 3 (bndNcWindow d (min δL η) η)
        (fun n => r n ∘ bnc0906Translate (cn n)) (r₀ ∘ bnc0906Translate c) ∧
       UniformJetLimit 2 (bndNcWindow d (min δL η) η)
        (fun n => φ n ∘ bnc0906Translate (cn n)) (φ₀ ∘ bnc0906Translate c)) ∧
      (let L := {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ c ∧
        p.2-p.1 ≤ δL ∧ p.1 ≤ c-d/2}
       UniformJetLimit 2 L Ω Ω₀ ∧ UniformJetLimit 2 L r r₀ ∧ UniformJetLimit 2 L φ φ₀)) :
    let G := fun t : ℝ => (1-ε₀)*(-q*Real.log (-t))
    let A := fC2Norm (a-2*σ) ((c-d/4)-(a-2*σ)) G+1
    let δ := min (d/2) (min (min δL η) (min η (delta14 (4*(1+|Λ|+A^2)))))
    0 < δ ∧ δ ≤ d/2 ∧ δ ≤ (min δL η) ∧ δ ≤ η ∧
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ p : ℝ × ℝ,
        a-(cn n-c) ≤ p.1 → p.1 ≤ c → p.1 ≤ p.2 → p.2 ≤ p.1+δ →
          bndJetError
            (bndJet (bnc04Domain (a-(cn n-c)) c (Xn n-(cn n-c)))
              (bndField (fun p => Ω n (p.1+(cn n-c),p.2+(cn n-c)))
                (fun p => r n (p.1+(cn n-c),p.2+(cn n-c)))
                (fun p => φ n (p.1+(cn n-c),p.2+(cn n-c)))) p)
            (bndJet (bnc04Domain (a-σ) c H) (bndField Ωe re φe) p) < ε := by
  have hδStar : 0 < min δL η := lt_min hδL hη
  let s := fun n => cn n-c
  let Ωh := fun n (p : ℝ × ℝ) => Ω n (p.1+s n,p.2+s n)
  let rh := fun n (p : ℝ × ℝ) => r n (p.1+s n,p.2+s n)
  let φh := fun n (p : ℝ × ℝ) => φ n (p.1+s n,p.2+s n)
  let F := fun n t => (1-εn n)*(-q*Real.log (-(t+s n)))
  let G := fun t => (1-ε₀)*(-q*Real.log (-t))
  let A := fC2Norm (a-2*σ) ((c-d/4)-(a-2*σ)) G+1
  let M := 4*(1+|Λ|+A^2)
  let δ := min (d/2) (min (min δL η) (min η (delta14 M)))
  have hs : Tendsto s atTop (𝓝 0) := by
    have hlim := (Elem.bn01_continuousOn.continuousAt (isOpen_Ioi.mem_nhds hε₀)).tendsto.comp hε
    simpa only [s,hcn,hc,Function.comp_def,sub_self] using hlim.sub_const (Elem.uEps ε₀)
  have hcneg : c < 0 := by rw [hc]; exact Elem.uEps_neg hε₀
  have hbneg : c-d/4 < 0 := by linarith
  have hab : a-2*σ < c-d/4 := by
    have hm := le_max_left d η
    linarith
  have hF : ∀ᶠ n in atTop, ContDiffOn ℝ 2 (F n) (Icc (a-2*σ) (c-d/4)) := by
    filter_upwards [hs.eventually (eventually_lt_nhds (by linarith : (0:ℝ) < -(c-d/4)))] with n hn
    apply contDiffOn_const.mul
    apply contDiffOn_const.mul
    apply ContDiffOn.log (by fun_prop)
    intro t ht
    have htneg : t+s n < 0 := by linarith [ht.2]
    exact (neg_pos.mpr htneg).ne'
  have hG : ContDiffOn ℝ 2 G (Icc (a-2*σ) (c-d/4)) := by
    apply contDiffOn_const.mul
    apply contDiffOn_const.mul
    exact contDiffOn_id.neg.log (fun t ht => (neg_pos.mpr (ht.2.trans_lt hbneg)).ne')
  have hdata : ∀ j ≤ 2, TendstoUniformlyOn
      (fun n => iteratedDerivWithin j (F n) (Icc (a-2*σ) (c-d/4)))
      (iteratedDerivWithin j G (Icc (a-2*σ) (c-d/4))) atTop (Icc (a-2*σ) (c-d/4)) := by
    simpa only [F,G,s,hcn,hc] using bndNc_logarithmic_data (q := q) hab hbneg hε₀ hε
  have hnorm (n : ℕ) := bndShift_normalized (s := s n) (hB n) (hr n) (hcentre n)
  have hcancel (n : ℕ) : cn n-s n=c := by dsimp [s]; ring
  have hBn (n : ℕ) : IsDoubleNullSolution 3 Λ
      (bnc04Domain (a-s n) c (Xn n-s n)) (Ωh n) (rh n) (φh n) := by
    simpa only [hcancel] using (hnorm n).1
  have hBshift : ∀ᶠ n in atTop,
      IsDoubleNullSolution 2 Λ (bnc04Domain (a-s n) c (Xn n-s n)) (Ωh n) (rh n) (φh n) ∧
      (∀ p ∈ bnc04Domain (a-s n) c (Xn n-s n), p ∉ centerLine → 0 < rh n p) ∧
      (∀ t, (t,t) ∈ bnc04Domain (a-s n) c (Xn n-s n) → rh n (t,t)=0 ∧
        partialV (bnc04Domain (a-s n) c (Xn n-s n)) (rh n) (t,t)=1/2 ∧
        Ωh n (t,t)=1 ∧ φh n (t,t)=F n t) := by
    apply Eventually.of_forall
    intro n
    refine ⟨GtMisc.gt19_solution_two (hBn n),?_,?_⟩
    · simpa only [hcancel] using (hnorm n).2.1
    · simpa only [hcancel] using (hnorm n).2.2
  have hM : 4*(1+|Λ|) ≤ M := by dsimp [M]; nlinarith [sq_nonneg A]
  have hδMpos : 0 < delta14 M := (GtCt14e.gtCt14 Λ hΛ M hM).1
  have hδ : 0 < δ := lt_min (by positivity) (lt_min hδStar (lt_min hη hδMpos))
  have hδd : δ ≤ d/2 := min_le_left _ _
  have hδStar' : δ ≤ (min δL η) := (min_le_right _ _).trans (min_le_left _ _)
  have hδη : δ ≤ η := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδM : δ ≤ delta14 M := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hlower := bndNc_fixed_lower_ambient hΛ hσ hd hδ hδd hab
    (by linarith : c ≤ H) hs (Eventually.of_forall (fun n => by
      have h := hHn n
      change c ≤ Xn n-s n
      dsimp [s]
      linarith)) hF hG hδM hdata hBshift (GtMisc.gt19_solution_two hBe) hre hce
  have hupper := bndNc_corner_of_bnc0906 hd hδL hη hδStar' hσ.le
    ha hH han hHn hB hB₀ hBe heq hBnc0906
  have hjets : ∀ ε > 0, ∀ᶠ n in atTop, ∀ p : ℝ × ℝ,
      a-s n ≤ p.1 → p.1 ≤ c → p.1 ≤ p.2 → p.2 ≤ p.1+δ →
        ‖bnc05Jet (bnc04Domain (a-s n) c (Xn n-s n)) (rh n) p-
          bnc05Jet (bnc04Domain (a-σ) c H) re p‖ < ε ∧
        ‖bnc05Jet (bnc04Domain (a-s n) c (Xn n-s n)) (fun q => Real.log (Ωh n q)) p-
          bnc05Jet (bnc04Domain (a-σ) c H) (fun q => Real.log (Ωe q)) p‖ < ε ∧
        ‖bnc05Jet (bnc04Domain (a-s n) c (Xn n-s n)) (φh n) p-
          bnc05Jet (bnc04Domain (a-σ) c H) φe p‖ < ε := by
    intro ε hε
    filter_upwards [hlower ε hε,hupper ε hε] with n hn hu p hp₁ hp₂ hp₃ hp₄
    rcases le_total p.1 (c-d) with h | h
    · exact hn p hp₁ h hp₃ hp₄
    · exact hu p h hp₂ hp₃ hp₄
  have hsub : ∀ᶠ n in atTop,
      {p : ℝ × ℝ | a-s n ≤ p.1 ∧ p.1 ≤ c ∧ p.1 ≤ p.2 ∧ p.2 ≤ p.1+δ} ⊆
        bnc04Domain (a-s n) c (Xn n-s n) ∧
      {p : ℝ × ℝ | a-s n ≤ p.1 ∧ p.1 ≤ c ∧ p.1 ≤ p.2 ∧ p.2 ≤ p.1+δ} ⊆
        bnc04Domain (a-σ) c H := by
    filter_upwards [hs.eventually (eventually_lt_nhds hσ)] with n hn
    constructor
    · intro p hp
      have h := hHn n
      exact ⟨hp.1,hp.2.1,hp.2.2.1,by dsimp [s] at *; linarith [hp.2.1,hp.2.2.2]⟩
    · intro p hp
      exact ⟨by linarith [hp.1],hp.2.1,hp.2.2.1,by linarith [hp.2.1,hp.2.2.2]⟩
  have herr := bndNc_l1_of_ambient_jets (Eventually.of_forall hBn) hBe hsub
    (fun ε hε => (hjets ε hε).mono (fun n hn p hp => hn p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2))
  refine ⟨hδ,hδd,hδStar',hδη,?_⟩
  intro ε hε
  exact (herr ε hε).mono (fun n hn p hp₁ hp₂ hp₃ hp₄ => hn p ⟨hp₁,hp₂,hp₃,hp₄⟩)

end CriticalCollapse.BnChainE
