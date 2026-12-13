module

public import CriticalCollapse.Proofs.RrChainB.FSourceEqualRadius

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData GammaCe Ri211 RiEps Elem

/-- RR-63-F: all paired Bondi differences and equal-radius initial
cone convergence on the constructed, canonically identified family. -/
theorem rr63F_constructedSourceContract {n : ℕ} {L eta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (heta : eta ∈ Ioc (0:ℝ) 1) :
    let theta := eta/(40*(n:ℝ))
    ∃ C > 0, ∃ U > 0, ∃ e > 0, ∀ a ∈ Ico (-U) (0:ℝ), ∃ M > 0,
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 a)),
      ∃ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
        S.domain = regionK (c^2) (curveCoeffEps c L 0/4) a ∧
        S.domainEps = regionIEps a (uEps eps) c L eps ∧
        EqOn S.OmegaSq (MiscBGB.bgSourceLapse hn hL a) S.domain ∧
        EqOn S.radius (MiscBGB.bgSourceRadius hn hL a) S.domain ∧
        EqOn S.phi (fun p => (c/b0c n)*MiscBGB.bgSourceScalar hn hL a p) S.domain ∧
        HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi ∧
        HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps ∧
        let D := S.domainEps
        let chart := Gt36.bondiMap S.radius
        let chartE := Gt36.bondiMap S.radiusEps
        let B := chart '' S.domain
        let BE := chartE '' D
        let inv := Function.invFunOn chart S.domain
        let invE := Function.invFunOn chartE D
        let ph := fun q => S.phi (inv q)
        let phe := fun q => S.phiEps (invE q)
        let gb := fun q => -2*partialU S.domain S.radius (inv q)
        let gbe := fun q => -2*partialU D S.radiusEps (invE q)
        let g := fun q => S.OmegaSq (inv q)/partialV S.domain S.radius (inv q)
        let ge := fun q => S.OmegaEpsSq (invE q)/partialV D S.radiusEps (invE q)
        let N := fun q => BondiConv2.bondiN B (gb q) ph q
        let NE := fun q => BondiConv2.bondiN BE (gbe q) phe q
        (∀ p ∈ D,
          (∀ i : ℕ, i ≤ 2 →
            |((partialV BE)^[i] ge) (chartE p)-((partialV B)^[i] g) (chart p)| ≤
              C*(eps*|p.2|^(-(i : ℝ))*|p.1/p.2|^(c^2+4*theta))) ∧
          |gbe (chartE p)-gb (chart p)| ≤ C*(eps*S.radius p*|p.1|^(1-4*theta)) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ 2 →
            |((partialV BE)^[j] gbe) (chartE p)-((partialV B)^[j] gb) (chart p)| ≤
              C*(eps*(S.radius p)^(2-j)*|p.1/p.2|^(c^2+(j : ℝ)-1+4*theta))) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ 2 →
            |((partialV BE)^[j] phe) (chartE p)-(1-eps)*((partialV B)^[j] ph) (chart p)| ≤
              C*(eps*S.radius p*|p.2|^(1-(j : ℝ))*|p.1/p.2|^(c^2+1/2+4*theta))) ∧
          |NE (chartE p)-(1-eps)*N (chart p)| ≤
            C*(eps*|p.1|^(1+c^2*(c^2+1)/(2*c^2)-c^2*(c^2+1)-4*theta)) ∧
          |partialV BE NE (chartE p)-(1-eps)*partialV B N (chart p)| ≤
            C*(eps*|p.1/p.2|^(c^2+1/2+4*theta))) ∧
        ∀ ρ : ℝ, (a,ρ) ∈ BE → (a,ρ) ∈ B ∧
          ∀ i : ℕ, i ≤ 2 →
            |((partialV BE)^[i] phe) (a,ρ)-((partialV B)^[i] ph) (a,ρ)| ≤ M*eps := by
  intro theta
  have hden : 0 < 40*(n:ℝ) := by positivity
  have ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))) :=
    ⟨div_pos heta.1 hden,div_le_div_of_nonneg_right heta.2 hden.le⟩
  obtain ⟨C,hC,UP,hUP,eP,heP,HP⟩ := rr63F_sourceBondiDifferences hn hL heta
  obtain ⟨UE,hUE,eE,heE,HE⟩ := rr63F_sourceEqualRadius hn hL heta
  obtain ⟨UD,hUD,_,eD,heD,_,HD⟩ := rr63Dc2I2_constructedSourceData hn hL ht
  let U := min UP (min UE UD)
  let e := min eP (min eE eD)
  refine ⟨C,hC,U,lt_min hUP (lt_min hUE hUD),e,lt_min heP (lt_min heE heD),?_⟩
  intro a ha
  have liftU {Z : ℝ} (h : U ≤ Z) : a ∈ Ico (-Z) 0 := ⟨(neg_le_neg h).trans ha.1,ha.2⟩
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  let d := (2*(n:ℝ)-1)/(2*(n:ℝ))
  let s := Real.sqrt d
  have hd : 0 ≤ d := by dsimp [d]; exact div_nonneg (by linarith only [hnR]) (by positivity)
  have hs : s^2 = d := Real.sq_sqrt hd
  have hs' : (-s)^2 = d := by simpa only [neg_sq] using hs
  have haE := liftU (show U ≤ UE from (min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨M1,hM1,H1⟩ := HE s hs a haE
  obtain ⟨M2,hM2,H2⟩ := HE (-s) hs' a haE
  let M := max M1 M2
  refine ⟨M,hM1.trans_le (le_max_left _ _),?_⟩
  intro c hc eps he
  have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo 0 (min Z (eps1 a)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  obtain ⟨S,hB,hD,hO,hr,hφ,hdB,hdD⟩ :=
    HD c hc a (liftU ((min_le_right _ _).trans (min_le_right _ _)))
      eps (liftE ((min_le_right _ _).trans (min_le_right _ _)))
  have hPaired := HP c hc a (liftU (min_le_left _ _)) eps (liftE (min_le_left _ _)) S hB hD hdB hdD
  refine ⟨S,hB,hD,hO,hr,hφ,hdB,hdD,hPaired,?_⟩
  have heE' : eps ∈ Ioo 0 (min eE (eps1 a)) :=
    liftE ((min_le_right _ _).trans (min_le_left _ _))
  have hcS : c^2 = s^2 := hc.trans hs.symm
  have hcSign : c = s ∨ c = -s := by
    rcases mul_eq_zero.mp (show (c-s)*(c+s) = 0 by nlinarith only [hcS]) with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (by linarith only [h])
  rcases hcSign with h | h
  · subst c
    intro ρ hρ
    obtain ⟨hρB,hρJets⟩ := H1 eps heE' S hB hD hr hφ hdB hdD ρ hρ
    exact ⟨hρB,fun i hi => (hρJets i hi).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he.1.le)⟩
  · subst c
    intro ρ hρ
    obtain ⟨hρB,hρJets⟩ := H2 eps heE' S hB hD hr hφ hdB hdD ρ hρ
    exact ⟨hρB,fun i hi => (hρJets i hi).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he.1.le)⟩

end CriticalCollapse.RrChainB
