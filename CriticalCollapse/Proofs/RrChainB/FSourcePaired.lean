module

public import CriticalCollapse.Proofs.RrChainB.ConsContract
public import CriticalCollapse.Proofs.RrChainB.FSourceFirst

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData GammaCe Ri211 Elem

/-- RR-63-F: all paired-point orders of I-g through I-l on the
actual full background and epsilon Bondi images. -/
theorem rr63F_sourceBondiDifferences {n : ℕ} {L eta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (heta : eta ∈ Ioc (0:ℝ) 1) :
    let theta := eta/(40*(n:ℝ))
    ∃ C > 0, ∃ U > 0, ∃ e > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U) (0:ℝ), ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps →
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
      ∀ p ∈ D,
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
          C*(eps*|p.1/p.2|^(c^2+1/2+4*theta)) := by
  intro theta
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < 40*(n:ℝ) := by positivity
  have ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))) :=
    ⟨div_pos heta.1 hden,div_le_div_of_nonneg_right heta.2 hden.le⟩
  obtain ⟨C1,hC1,U1,hU1,e1,he1,H1⟩ := rr63F_sourceFirstBondi hn hL ht
  obtain ⟨C2,hC2,U2,hU2,e2,he2,H2⟩ := rr63Dc2Cons_sourceContract hn hL heta
  let Cγ := C2*theta⁻¹^3
  let C := C1+C2+Cγ
  let U := min U1 U2
  let e := min e1 e2
  have ht0 := ht.1
  have hCγ : 0 < Cγ := by dsimp [Cγ]; positivity
  have h1 : C1 ≤ C := by dsimp only [C]; linarith only [hC2,hCγ]
  have h2 : C2 ≤ C := by dsimp only [C]; linarith only [hC1,hCγ]
  have h3 : Cγ ≤ C := by dsimp only [C]; linarith only [hC1,hC2]
  refine ⟨C,by dsimp only [C]; positivity,U,lt_min hU1 hU2,e,lt_min he1 he2,?_⟩
  intro c hc uIn hu eps he S hd hdE hcB hcE D chart chartE B BE inv invE ph phe gb gbe g ge N NE p hp
  have liftU {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo 0 (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  obtain ⟨hg₀,hg₁,hb₀,hb₁,hp₁,hn₀⟩ :=
    H1 c hc uIn (liftU (min_le_left _ _)) eps (liftE (min_le_left _ _)) S hd hdE hcB hcE p hp
  obtain ⟨hp₂,hn₁,hb₂,hg₂⟩ :=
    H2 c hc uIn (liftU (min_le_right _ _)) eps (liftE (min_le_right _ _)) S hd hdE hcB hcE p hp
  have grow {a b w : ℝ} (ha : 0 < a) (hab : a ≤ C) (h : |b| ≤ a*w) : |b| ≤ C*w := by
    have hw : 0 ≤ w := by
      by_contra! hw
      exact (lt_irrefl 0) ((abs_nonneg b).trans_lt (h.trans_lt (mul_neg_of_pos_of_neg ha hw)))
    exact h.trans (mul_le_mul_of_nonneg_right hab hw)
  let X := |p.1/p.2|
  let V := |p.2|
  let r := S.radius p
  let dt := 1+c^2*(c^2+1)/(2*c^2)-c^2*(c^2+1)-4*theta
  have bG0 := grow (w := eps*X^(c^2+4*theta)) hC1 h1 (hg₀.trans_eq (by ring))
  have bG1 := grow (w := eps*V⁻¹*X^(c^2+4*theta)) hC1 h1 (hg₁.trans_eq (by ring))
  have bB0 := grow (w := eps*r*|p.1|^(1-4*theta)) hC1 h1 (hb₀.trans_eq (by ring))
  have bB1 := grow (w := eps*r*X^(c^2+4*theta)) hC1 h1 (hb₁.trans_eq (by ring))
  have bP1 := grow (w := eps*r*X^(c^2+1/2+4*theta)) hC1 h1 (hp₁.trans_eq (by ring))
  have bN0 := grow (w := eps*|p.1|^dt) hC1 h1 (hn₀.trans_eq (by ring))
  have bB2 := grow (w := eps*X^(c^2+1+4*theta)) hC2 h2 (hb₂.trans_eq (by ring))
  have bP2 := grow (w := eps*r*V⁻¹*X^(c^2+1/2+4*theta)) hC2 h2
    (hp₂.trans_eq (by ring))
  have bN1 := grow (w := eps*X^(c^2+1/2+4*theta)) hC2 h2 (hn₁.trans_eq (by ring))
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    interval_cases i
    · simpa only [Function.iterate_zero,id_eq,Nat.cast_zero,neg_zero,Real.rpow_zero,mul_one]
        using bG0
    · simpa only [Function.iterate_one,Nat.cast_one,Real.rpow_neg_one]
        using bG1
    · have h₂ : |partialV BE (partialV BE ge) (chartE p)-partialV B (partialV B g) (chart p)| ≤
          Cγ*(eps*|p.2|^(-2:ℝ)*|p.1/p.2|^(c^2+4*theta)) := by
        refine hg₂.trans_eq ?_
        rw [show (-2:ℝ) = -(2:ℝ) by norm_num,Real.rpow_neg (abs_nonneg _),Real.rpow_two]
        dsimp only [Cγ]
        ring
      simpa only [Function.iterate_succ_apply',Function.iterate_zero,id_eq,Nat.cast_ofNat]
        using grow hCγ h3 h₂
  · exact bB0
  · intro j hj1 hj2
    interval_cases j
    · simpa only [Function.iterate_one,Nat.cast_one,add_sub_cancel_right,
        show (2:ℕ)-1=1 by omega,pow_one]
        using bB1
    · simpa only [Function.iterate_succ_apply',Function.iterate_zero,id_eq,
        Nat.cast_ofNat,show (2:ℕ)-2=0 by omega,pow_zero,mul_one,
        show c^2+(2:ℝ)-1 = c^2+1 by ring]
        using bB2
  · intro j hj1 hj2
    interval_cases j
    · simpa only [Function.iterate_one,Nat.cast_one,sub_self,Real.rpow_zero,mul_one]
        using bP1
    · simpa only [Function.iterate_succ_apply',Function.iterate_zero,id_eq,
        Nat.cast_ofNat,show (1:ℝ)-2 = -1 by norm_num,Real.rpow_neg_one]
        using bP2
  · exact bN0
  · exact bN1

end CriticalCollapse.RrChainB
