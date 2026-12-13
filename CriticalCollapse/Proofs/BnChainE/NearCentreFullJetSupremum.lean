module

public import CriticalCollapse.Proofs.BnChainE.CornerSource
public import CriticalCollapse.Proofs.BnChainE.ShiftedCentre
public import CriticalCollapse.Proofs.BnChainE.FixedNearWidth
public import CriticalCollapse.Proofs.BnChainE.NearOnPrescribedCharts
public import CriticalCollapse.Proofs.BnChainE.SourceBoundary

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Filter Topology DoubleNull B0 B0x287 Elem BnChainA BnChainD Bnc181 GtCt14

/-- Graph node BND-NC.
The supremum of the full order-two coordinate jet error, including both mixed
partials, tends to zero on the moving near-centre strip. -/
private theorem fullNearStripSupremum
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
      Tendsto (fun n =>
        let s := cn n-c
        let Dn := bnc04Domain (a-s) c (Xn n-s)
        let De := bnc04Domain (a-σ) c H
        let N := {p : ℝ × ℝ | a-s ≤ p.1 ∧ p.1 ≤ c ∧ p.1 ≤ p.2 ∧ p.2 ≤ p.1+δ}
        sSup ((fun p =>
          ‖bnc05Jet Dn (fun q => r n (q.1+s,q.2+s)) p-bnc05Jet De re p‖ +
          ‖bnc05Jet Dn (fun q => Real.log (Ω n (q.1+s,q.2+s))) p -
            bnc05Jet De (fun q => Real.log (Ωe q)) p‖ +
          ‖bnc05Jet Dn (fun q => φ n (q.1+s,q.2+s)) p-bnc05Jet De φe p‖) '' N))
        atTop (𝓝 0) := by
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
  refine ⟨hδ,hδd,hδStar',hδη,?_⟩
  apply (bndBulk_eventual_sup (fun _ _ _ => by positivity) ?_).2.2
  intro ε hε
  filter_upwards [hjets (ε/3) (by positivity)] with n hn p hp
  obtain ⟨hr,hw,hφ⟩ := hn p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  linarith

/-- Graph node BND-NC.
On the prescribed charts the translated near-centre strip has full C²
convergence in the supremum of the three complete coordinate jets through
order two. The reference extension and width precede the sequence. -/
theorem bndNc_full_jet_sup_on_prescribed_charts_of_inputs
    {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V0 εa εb vStar Vsharp εStar κ₁ ε₀ d δL η : ℝ}
    {Ωbg rbg φbg : ℝ × ℝ → ℝ}
    {Ω r φ ΩV rV φV : ℝ → ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (huIn : uIn < 0) (hV0 : 0 < V0)
    (hs : IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωbg rbg φbg)
    (hslope : ∀ p ∈ b0P n uIn V0, 0 < partialV (b0P n uIn V0) rbg p)
    (ha : 0 < εa) (hε₀ : εa < ε₀ ∧ ε₀ < εb)
    (hvStar : vStar ∈ Ioo (uEps εa) 0)
    (hd : 0 < d) (hδL : 0 < δL) (hη : 0 < η)
    (hleft : uIn+max d η ≤ uEps εb) (hsplice : uEps εa+η ≤ vStar)
    (hVsharp : 0 ≤ Vsharp)
    (hVfit : ∀ ε ∈ Icc εa εb, Vsharp ≤ bnTildeV n uIn V0 Ωbg rbg ε V0) :
    let H := bnc01CommonCoordinate n vStar
    let J := Icc (b0VGamma n uIn) V0
    let G := Function.invFunOn H J
    let D := (fun p : ℝ × ℝ => (p.1,H p.2)) '' b0P n uIn V0
    let Ωξ := fun p : ℝ × ℝ => Ωbg (p.1,G p.2)/derivWithin H J (G p.2)
    let rξ := fun p : ℝ × ℝ => rbg (p.1,G p.2)
    let φξ := fun p : ℝ × ℝ => φbg (p.1,G p.2)
    let Vcut := fun ε => Function.invFunOn (bnTildeV n uIn V0 Ωbg rbg ε) (Icc 0 V0) Vsharp
    let X := fun ε => H (Vcut ε)
    let KV := fun ε => {p : ℝ × ℝ |
      uIn ≤ p.1 ∧ p.1 ≤ uEps ε ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ Vcut ε}
    let K := fun ε => bnc04Domain uIn (uEps ε) (X ε)
    let toXi := fun p : ℝ × ℝ => (p.1, H p.2)
    let cone := fun ε : ℝ => {p : ℝ × ℝ | p.1=uEps ε ∧ p.2 ∈ Icc (uEps ε) (X ε)}
    ∀ (_hBn05 : ∃ c₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) εStar,
      IsDoubleNullSolution 3 Λ (K ε) (Ω ε) (r ε) (φ ε) ∧
      IsDoubleNullSolution 3 Λ (KV ε) (ΩV ε) (rV ε) (φV ε) ∧
      (∀ p ∈ KV ε, ΩV ε p = Ω ε (toXi p) * derivWithin H J p.2 ∧
        rV ε p = r ε (toXi p) ∧ φV ε p = φ ε (toXi p)) ∧
      (∀ p ∈ cone ε, Ω ε p=(2 : ℝ)^(ε*(2-ε))*
          (Ωξ p/partialV D rξ p)^((1-ε)^2)*partialV D rξ p ∧
        r ε p=rξ p ∧ φ ε p=(1-ε)*φξ p) ∧
      (∀ p ∈ K ε ∩ centerLine,
        r ε p=0 ∧ Ω ε p=1 ∧
        partialV (K ε) (r ε) p=1/2 ∧
        hawkingMass Λ (K ε) (Ω ε) (r ε) p=0 ∧
        φ ε p=(1-ε)*(-(b0c n)*Real.log (-p.1))) ∧
      (∀ p ∈ K ε,
        0 < partialV (K ε) (r ε) p) ∧
      (∀ p ∈ K ε, p ∉ centerLine → 0 < r ε p) ∧
      (∀ ξ ∈ Icc uIn (X ε), c₀ ≤ partialV (K ε) (r ε) (uIn,ξ)) ∧
      (∀ V ∈ Icc (b0VGamma n uIn) (Vcut ε),
        c₀*κ₁ ≤ partialV (KV ε) (rV ε) (uIn,V)))
    (_hJ : Icc εa εb ⊆ Ioo 0 εStar)
    (_hBnc0906 : ∀ εn : ℕ → ℝ, (∀ n, εn n ∈ Icc εa εb) →
      Tendsto εn atTop (𝓝 ε₀) →
      (UniformJetLimit 2 (bndNcWindow d (min δL η) η)
        (fun n => Ω (εn n) ∘ bnc0906Translate (Elem.uEps (εn n)))
        (Ω ε₀ ∘ bnc0906Translate (Elem.uEps ε₀)) ∧
       UniformJetLimit 3 (bndNcWindow d (min δL η) η)
        (fun n => r (εn n) ∘ bnc0906Translate (Elem.uEps (εn n)))
        (r ε₀ ∘ bnc0906Translate (Elem.uEps ε₀)) ∧
       UniformJetLimit 2 (bndNcWindow d (min δL η) η)
        (fun n => φ (εn n) ∘ bnc0906Translate (Elem.uEps (εn n)))
        (φ ε₀ ∘ bnc0906Translate (Elem.uEps ε₀))) ∧
      (let L := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ Elem.uEps ε₀ ∧
        p.2-p.1 ≤ δL ∧ p.1 ≤ Elem.uEps ε₀-d/2}
       UniformJetLimit 2 L (fun n => Ω (εn n)) (Ω ε₀) ∧
       UniformJetLimit 2 L (fun n => r (εn n)) (r ε₀) ∧
       UniformJetLimit 2 L (fun n => φ (εn n)) (φ ε₀))),
    ∃ σ > 0, σ < 1 ∧ ∃ Ωe re φe : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (bnc04Domain (uIn-σ) (Elem.uEps ε₀) (X ε₀)) Ωe re φe ∧
      (EqOn Ωe (Ω ε₀) (bnc04Domain uIn (Elem.uEps ε₀) (X ε₀)) ∧
        EqOn re (r ε₀) (bnc04Domain uIn (Elem.uEps ε₀) (X ε₀)) ∧
        EqOn φe (φ ε₀) (bnc04Domain uIn (Elem.uEps ε₀) (X ε₀))) ∧
      (∀ p ∈ bnc04Domain (uIn-σ) (Elem.uEps ε₀) (X ε₀) ∩ centerLine,
        re p=0 ∧ partialV (bnc04Domain (uIn-σ) (Elem.uEps ε₀) (X ε₀)) re p=1/2 ∧
          Ωe p=1 ∧ φe p=(1-ε₀)*(-(b0c n)*Real.log (-p.1))) ∧
      (∀ p ∈ bnc04Domain (uIn-σ) (Elem.uEps ε₀) (X ε₀), p ∉ centerLine → 0 < re p) ∧
      (∀ v ∈ Icc (Elem.uEps ε₀) (X ε₀),
          let p := (uEps ε₀,v)
          Ωe p=(2 : ℝ)^(ε₀*(2-ε₀))*(Ωξ p/partialV D rξ p)^((1-ε₀)^2)*
              partialV D rξ p ∧ re p=rξ p ∧ φe p=(1-ε₀)*φξ p) ∧
      ∃ δ > 0, δ ≤ d/2 ∧ δ ≤ min δL η ∧ δ ≤ η ∧
        ∀ εn : ℕ → ℝ, (∀ n, εn n ∈ Icc εa εb) → Tendsto εn atTop (𝓝 ε₀) →
          Tendsto (fun n =>
            let s := Elem.uEps (εn n)-Elem.uEps ε₀
            let Dn := bnc04Domain (uIn-s) (Elem.uEps ε₀) (X (εn n)-s)
            let De := bnc04Domain (uIn-σ) (Elem.uEps ε₀) (X ε₀)
            let N := {p : ℝ × ℝ |
              uIn-s ≤ p.1 ∧ p.1 ≤ Elem.uEps ε₀ ∧ p.1 ≤ p.2 ∧ p.2 ≤ p.1+δ}
            sSup ((fun p =>
              ‖bnc05Jet Dn (fun q => r (εn n) (q.1+s,q.2+s)) p-bnc05Jet De re p‖ +
              ‖bnc05Jet Dn (fun q => Real.log (Ω (εn n) (q.1+s,q.2+s))) p -
                bnc05Jet De (fun q => Real.log (Ωe q)) p‖ +
              ‖bnc05Jet Dn (fun q => φ (εn n) (q.1+s,q.2+s)) p-bnc05Jet De φe p‖) '' N))
            atTop (𝓝 0) := by
  intro H J G D Ωξ rξ φξ Vcut X KV K toXi cone hBn05 hJ hBnc0906
  have hab : εa < εb := hε₀.1.trans hε₀.2
  have hsmall (ε : ℝ) (hε : ε ∈ Icc εa εb) : uIn < uEps ε := by
    have hmono := bn01_strictAntiOn.antitoneOn (ha.trans_le hε.1)
      (ha.trans_le hab.le) hε.2
    linarith only [hmono,hleft,hd,le_max_left d η]
  have hext : regionExt uIn V0 ⊆ b0P n uIn V0 := fun p hp =>
    ⟨hp.1,hp.2.1,(b0Vchart_neg (n := n) hp.2.1).le.trans hp.2.2.1,hp.2.2.2⟩
  have hpos (p : ℝ × ℝ) (hp : p ∈ regionExt uIn V0) :
      0 < partialV (regionExt uIn V0) rbg p := by
    rw [Model2.partialV_subset hext (CovRootA.uniqueDiffOn_regionExt hV0) hp
      (hs.2.2.2.1.differentiableOn (by norm_num) p (hext hp))]
    exact hslope p (hext hp)
  have hgeometry := bndStability_source_window_geometry (n := n) hn hV0
    (hs.2.2.1.mono hext) (hs.2.2.2.1.mono hext)
    (fun p hp => hs.2.2.2.2.2.1 p (hext hp)) hpos ha hsmall hvStar.2 hVsharp hVfit hleft hsplice
  obtain ⟨_,_,hB⟩ := hBn05
  obtain ⟨hB₀,_,_,htop₀,hcentre₀,_,_,_,_⟩ := hB ε₀ (hJ ⟨hε₀.1.le,hε₀.2.le⟩)
  have hmem : ε₀ ∈ Icc εa εb := ⟨hε₀.1.le,hε₀.2.le⟩
  obtain ⟨σ,hσ,hσ1,Ωe,re,φe,hBe,heq,hce,hre,htop⟩ :=
    bndExt_fixed_member_of_source_data hn hΛ huIn hV0 hs hslope ha hab hsmall
      hvStar hVsharp hVfit hmem hB₀
      (fun p hp => by
        obtain ⟨hr,hΩ,hder,_,hφ⟩ := hcentre₀ p hp
        exact ⟨hr,hΩ,hder,hφ⟩)
      (fun ξ hξ => htop₀ (uEps ε₀,ξ) ⟨rfl,hξ⟩)
  let Gc := fun t : ℝ => (1-ε₀)*(-(b0c n)*Real.log (-t))
  let A := fC2Norm (uIn-2*σ) ((Elem.uEps ε₀-d/4)-(uIn-2*σ)) Gc+1
  let δ := min (d/2) (min (min δL η) (min η (delta14 (4*(1+|Λ|+A^2)))))
  have hall (εn : ℕ → ℝ) (hεn : ∀ n, εn n ∈ Icc εa εb)
      (hlim : Tendsto εn atTop (𝓝 ε₀)) :=
    fullNearStripSupremum (q := b0c n) hΛ hσ hd hδL hη (hJ hmem).1 rfl
      (fun _ => rfl) hlim (hgeometry ε₀ hmem).1 (hgeometry ε₀ hmem).2
      (fun n => (hgeometry (εn n) (hεn n)).1)
      (fun n => (hgeometry (εn n) (hεn n)).2)
      (fun n => (hB (εn n) (hJ (hεn n))).1)
      (fun n => (hB (εn n) (hJ (hεn n))).2.2.2.2.2.2.1)
      (fun n t ht => by
        obtain ⟨hz,hΩ,hv,_,hφ⟩ := (hB (εn n) (hJ (hεn n))).2.2.2.2.1 (t,t) ⟨ht,rfl⟩
        exact ⟨hz,hv,hΩ,hφ⟩)
      (hB ε₀ (hJ hmem)).1 hBe hre
      (fun t ht => hce (t,t) ⟨ht,rfl⟩)
      ⟨heq.1.symm,heq.2.1.symm,heq.2.2.symm⟩ (hBnc0906 εn hεn hlim)
  have hconst := hall (fun _ => ε₀) (fun _ => hmem) tendsto_const_nhds
  refine ⟨σ,hσ,hσ1,Ωe,re,φe,hBe,heq,hce,hre,htop,δ,
    hconst.1,hconst.2.1,hconst.2.2.1,hconst.2.2.2.1,?_⟩
  intro εn hεn hlim
  exact (hall εn hεn hlim).2.2.2.2


end CriticalCollapse.BnChainE
