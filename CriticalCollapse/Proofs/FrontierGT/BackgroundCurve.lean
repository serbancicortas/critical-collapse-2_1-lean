module

public import CriticalCollapse.Proofs.Prio4.FirstStripAmbientBackgroundCurve
public import CriticalCollapse.Proofs.FrontierSeam.BackgroundRelative
public import CriticalCollapse.Proofs.RrChainA.ParameterSource
public import CriticalCollapse.Proofs.Ria279.Closure
public import CriticalCollapse.Proofs.Ria279.ScalarFirst
public import CriticalCollapse.Proofs.ReadyC178.GammaGar
public import CriticalCollapse.Proofs.Riid288.Main
public import CriticalCollapse.Proofs.MiscBGB.BackgroundClosed
public import CriticalCollapse.Proofs.Ria279.C2MainRoot
public import CriticalCollapse.Proofs.MiscBGB.U9Closed

@[expose] public section
namespace CriticalCollapse.FrontierGT

open Set B0 B0x287 Elem Ri211 Model2 NCData

/-- Graph node BG-CEPS: all five bounds on the
actual epsilon curve of the standing Branch-Zero background in its
centre-normalized chart, with constants chosen before the cone and epsilon. -/
theorem bgCeps {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ epsP4 > 0, ∃ U > 0, ∃ C > 0,
    let epsBG := min epsP4 (1/20 : ℝ)
    0 < epsBG ∧
    ∀ uIn ∈ Ico (-U) 0, ∀ V0 > 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ω) (fun p => r (toUV n p)) (fun p => φ (toUV n p)) →
    let c := b0c n
    let D := b0D uIn
    let Ωb := paperLapse n Ω
    let rb := fun p => r (toUV n p)
    let φb := fun p => φ (toUV n p)
    ∀ eps ∈ Ioc (0:ℝ) epsBG, ∀ u ∈ Icc uIn (uEps eps),
      let p := (u,vCurveEps c Λ eps u)
      let γ := renormLapse D Ωb rb p
      let α := c^2*(c^2+1)
      |partialV D (fun q => Real.log (renormLapse D Ωb rb q)) p-(c^2/|p.2|)| ≤
        C*|u|^(2-α)/|p.2| ∧
      C⁻¹*|u|^(-c^2*((cEps c eps)^2+1)) ≤ γ ∧
      γ ≤ C*|u|^(-c^2*((cEps c eps)^2+1)) ∧
      |Real.log γ-(Real.log 2-2*c^2*Real.log (4*Real.sqrt (|p.2|/|u|)))| ≤ C*|u|^(2-α) ∧
      |partialV D rb p-1/2| ≤ C*|u|^(2-α) ∧ partialV D rb p ∈ Icc (1/4) (3/4) ∧
      |rb p-|u|/2| ≤ C*(|u|^3+|u|^(c^2+2)) ∧
      |partialU D rb p+1/2| ≤ C*|u|^2 ∧
      |partialV D φb p-c/(Real.sqrt (|u| * |p.2|)+|p.2|)| ≤ C*|u|^(1-α) ∧
      ∃ e : ℝ, partialV D φb p=(c/(Real.sqrt (|u| * |p.2|)+|p.2|))*(1+e) ∧
        |e| ≤ C*|u|^(2-α) := by
  obtain ⟨e,he,_,_,UB,hUB,C,hC,HB⟩ := Prio4.bgCeps_onAmbientBackground hn hΛ
  obtain ⟨UP,hUP,_,_,_,_,_,_,_,eBase,_,hRR⟩ :=
    RrChainA.rrP_source hn hΛ (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨_,_,_,_,U9,hU9,_,_,e9,he9,_⟩ := MiscBGB.u9Bg hn hΛ
  let eP := min eBase (min e9 e)
  let U := min UB (min UP U9)
  have heP : 0 < eP := (hRR (min e9 e) (lt_min he9 he)).1
  refine ⟨eP,heP,U,lt_min hUB (lt_min hUP hU9),C,hC,
    lt_min heP (by norm_num),?_⟩
  intro uIn hu V0 hV0 Ω r φ hSol hCenter c D Ωb rb φb eps heps u huu
  have hu' : uIn ∈ Ico (-UB) 0 :=
    ⟨(neg_le_neg (min_le_left UB (min UP U9))).trans hu.1,hu.2⟩
  have heps' : eps ∈ Ioc (0 : ℝ) e := ⟨heps.1,
    heps.2.trans ((min_le_left _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))⟩
  exact (HB uIn hu' V0 hV0 Ω r φ hSol hCenter eps heps' u huu).2


/-- Graph node BG-CEPS, in the source enlarged
Region I carrier. Both signs of c are allowed with the same cutoff and
constant. The standing fields solve the centre-normalized background
problem on the whole enlarged strip. -/
theorem bgCeps_regionI {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ epsP4 > 0, ∃ U0 > 0, ∃ C > 0,
      let epsBG := min epsP4 (1/20 : ℝ)
      0 < epsBG ∧
      ∀ uIn ∈ Ico (-U0) 0,
      ∀ c : ℝ, c^2 = 1-1/(2*(n : ℝ)) →
      let K := (4:ℝ)^(zC c)*|Λ|^(1/c^2)
      let D := regionK (c^2) (K/4) uIn
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ D Ω r φ →
      HasCenterData D (phiCenterLog c) Ω r φ →
      ∀ eps ∈ Ioc (0:ℝ) epsBG, ∀ u ∈ Icc uIn (Elem.uEps eps),
      let p := (u,vCurveEps c Λ eps u)
      let g := renormLapse D Ω r p
      let a := c^2*(c^2+1)
      |partialV D (fun q => Real.log (renormLapse D Ω r q)) p-(c^2/|p.2|)| ≤ C*|u|^(2-a)/|p.2| ∧
      C⁻¹*|u|^(-c^2*((cEps c eps)^2+1)) ≤ g ∧
      g ≤ C*|u|^(-c^2*((cEps c eps)^2+1)) ∧
      |Real.log g-(Real.log 2-2*c^2*Real.log (4*Real.sqrt (|p.2|/|u|)))| ≤ C*|u|^(2-a) ∧
      |partialV D r p-1/2| ≤ C*|u|^(2-a) ∧ partialV D r p ∈ Icc (1/4) (3/4) ∧
      |r p-|u|/2| ≤ C*(|u|^3+|u|^(c^2+2)) ∧
      |partialU D r p+1/2| ≤ C*|u|^2 ∧
      |partialV D φ p-c/(Real.sqrt (|u| *|p.2|)+|p.2|)| ≤ C*|u|^(1-a) ∧
      ∃ e : ℝ, partialV D φ p=(c/(Real.sqrt (|u| *|p.2|)+|p.2|))*(1+e) ∧
        |e| ≤ C*|u|^(2-a) := by
  let c₀ := b0c n
  have hc₀ := b0Par_c_sq n hn
  have hcB := (b0Par_c_sq_mem n hn).1
  obtain ⟨ep,hep,_,Up,hUp,Cp,hCp,Hp⟩ :=
    MiscBGA.bgCeps_solution c₀ Λ hΛ hcB.1 hcB.2
  obtain ⟨en,hen,_,Un,hUn,Cn,hCn,Hn⟩ :=
    MiscBGA.bgCeps_solution (-c₀) Λ hΛ
      (by simpa only [neg_sq] using hcB.1) (by simpa only [neg_sq] using hcB.2)
  obtain ⟨UP,hUP,_,_,_,_,_,_,_,eBase,_,hRR⟩ :=
    RrChainA.rrP_source hn hΛ (show (0 : ℝ) < 1 by norm_num)
  let U := min UP (min Up Un)
  let eP := min eBase (min ep en)
  let C := Cp+Cn
  have heP : 0 < eP := (hRR (min ep en) (lt_min hep hen)).1
  refine ⟨eP,heP,U,lt_min hUP (lt_min hUp hUn),C,add_pos hCp hCn,
    lt_min heP (by norm_num),?_⟩
  intro uIn hu c hc K D Ω r φ hSol hCenter eps heps u huu p γ α
  have huP : uIn ∈ Ico (-Up) 0 :=
    ⟨(neg_le_neg ((min_le_right UP (min Up Un)).trans (min_le_left _ _))).trans hu.1,hu.2⟩
  have huN : uIn ∈ Ico (-Un) 0 :=
    ⟨(neg_le_neg ((min_le_right UP (min Up Un)).trans (min_le_right _ _))).trans hu.1,hu.2⟩
  have he' : eps ≤ min ep en := heps.2.trans
    ((min_le_left _ _).trans (min_le_right _ _))
  have hcSign : c = c₀ ∨ c = -c₀ := sq_eq_sq_iff_eq_or_eq_neg.mp (hc.trans hc₀.symm)
  suffices ∃ C₁ > 0, C₁ ≤ C ∧
      |partialV D (fun q => Real.log (renormLapse D Ω r q)) p-(c^2/|p.2|)| ≤ C₁*|u|^(2-α)/|p.2| ∧
      C₁⁻¹*|u|^(-c^2*((cEps c eps)^2+1)) ≤ γ ∧
      γ ≤ C₁*|u|^(-c^2*((cEps c eps)^2+1)) ∧
      |Real.log γ-(Real.log 2-2*c^2*Real.log (4*Real.sqrt (|p.2|/|u|)))| ≤ C₁*|u|^(2-α) ∧
      |partialV D r p-1/2| ≤ C₁*|u|^(2-α) ∧ partialV D r p ∈ Icc (1/4) (3/4) ∧
      |r p-|u|/2| ≤ C₁*(|u|^3+|u|^(c^2+2)) ∧
      |partialU D r p+1/2| ≤ C₁*|u|^2 ∧
      |partialV D φ p-c/(Real.sqrt (|u| *|p.2|)+|p.2|)| ≤ C₁*|u|^(1-α) ∧
      ∃ e : ℝ, partialV D φ p=(c/(Real.sqrt (|u| *|p.2|)+|p.2|))*(1+e) ∧
        |e| ≤ C₁*|u|^(2-α) by
    obtain ⟨C₁,hC₁,hLe,h1,h2l,h2u,hLog,h3,h3',h4,h5u,h5v,e,he,heC⟩ := this
    have hInv : C⁻¹ ≤ C₁⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le hC₁ hLe
    refine ⟨h1.trans ?_,?_,h2u.trans ?_,hLog.trans ?_,h3.trans ?_,h3',
      h4.trans ?_,h5u.trans ?_,h5v.trans ?_,e,he,heC.trans ?_⟩
    · exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hLe (by positivity)) (abs_nonneg _)
    · exact (mul_le_mul_of_nonneg_right hInv (by positivity)).trans h2l
    all_goals exact mul_le_mul_of_nonneg_right hLe (by positivity)
  rcases hcSign with h | h
  · subst c
    exact ⟨Cp,hCp,le_add_of_nonneg_right hCn.le,
      Hp uIn huP Ω r φ hSol hCenter eps ⟨heps.1,he'.trans (min_le_left _ _)⟩ u huu⟩
  · subst c
    exact ⟨Cn,hCn,le_add_of_nonneg_left hCp.le,
      Hn uIn huN Ω r φ hSol hCenter eps ⟨heps.1,he'.trans (min_le_right _ _)⟩ u huu⟩

end CriticalCollapse.FrontierGT
