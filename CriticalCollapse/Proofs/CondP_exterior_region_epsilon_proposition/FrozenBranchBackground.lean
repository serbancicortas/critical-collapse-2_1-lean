module

public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.SmallPowerAttained
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.FullBackground
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.Background

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 BdFam BnChainA DoubleNull Elem GammaCe Gcc258 Geom Gt36
  LocRi191 NCData P66ExtA Prio10 RrChainA RrChainC RrChainD Rrx294

/-- The supplied frozen background gives the estimates on the full physical chart
of each compatible attained development, with a cutoff chosen after the background. -/
theorem exteriorFrozen_zeroEdge_on_development (n : ℕ) (hn : 4 ≤ n) {Λ Cbg eta : ℝ}
    (hΛ : Λ < 0) (hCbg : 0 < Cbg) (heta : 0 < eta) (heta1 : eta ≤ 1) :
    ∃ C > 0, ∃ U > 0, ∃ VStar > 0,
      ∀ uIn ∈ Ico (-U) (0 : ℝ), ∀ V0 ∈ Ioc (0 : ℝ) VStar,
      ∀ Op rp fp OV rV fV : ℝ × ℝ → ℝ,
      IsSection3to5Background n (b0c n) Λ uIn V0 Cbg Op rp fp OV rV fV →
      let Ωb := fun p : ℝ × ℝ => if p.2 < 0 then 2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1)*
        Op (p.1,-|p.2|^(2*(n:ℝ))) else OV p
      let rb := fun p : ℝ × ℝ => if p.2 < 0 then rp (p.1,-|p.2|^(2*(n:ℝ))) else rV p
      let φb := fun p : ℝ × ℝ => if p.2 < 0 then fp (p.1,-|p.2|^(2*(n:ℝ))) else fV p
      ∃ e > 0, ∀ eps ∈ Ioo (0 : ℝ) e,
      let c := b0c n
      let t := uEps eps
      let v := epsilonSeam c Λ eps
      let vE := epsilonVSeam n c Λ eps
      let L := b0VGamma n t
      let w := tildeV eps (c^2) |t| (fun z => Ωb (t,z)/partialV (b0P n uIn V0) rb (t,z))
      let F := Function.invFunOn w (Icc vE V0)
      let J := Icc (w vE) (w V0)
      let PT := Icc uIn t ×ˢ J
      let ψ := phiCenterLog ((1-eps)*c)
      ∀ K j : ℝ → ℝ, ∀ XL : ℝ → ℝ × ℝ × ℝ,
      ∀ d : BackwardDevelopment 3 Λ (kM uIn t (K V0)) (dataM uIn t (K V0)) centerLine ψ
        (fun p => Real.exp (mixedDatum t ψ XL p).2.1)
        (fun p => (mixedDatum t ψ XL p).1)
        (fun p => (mixedDatum t ψ XL p).2.2),
        EqOn K (inverseOutgoingChart n) (Icc L (b0VC n Λ t)) →
        (∀ z, HasDerivAt K (j z) z ∧ 0 < j z) →
        IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc L V0)) (Icc L V0) (Icc t (K V0)) →
        (∀ z ∈ Icc L V0, d.radius (t,K z) = rb (t,z) ∧ d.scalar (t,K z) = (1-eps)*φb (t,z)) →
        d.domain = kM uIn t (K V0) →
        IsIncrDiffeoOn 4 w F (Icc vE V0) J →
        let rOut := outgoingChartField (K ∘ F) d.radius
        let φOut := outgoingChartField (K ∘ F) d.scalar
        DifferentiableOn ℝ rOut PT → DifferentiableOn ℝ φOut PT →
        ∀ u ∈ Icc uIn t, |u|^eta ≤ eps →
          |bondiGammabar PT rOut (u,0) - bondiGammabar (b0P n uIn V0) rb (u,0)| ≤ C*eps*|u|^(2-eta) ∧
          |partialU PT φOut (u,0) - (1-eps)*partialU (b0P n uIn V0) φb (u,0)| ≤
            C*eps*|u|^(1-b0alpha n-eta) := by
  obtain ⟨C,hC,Vs,hVs,Us,hUs,hUs1,e,he,_,run⟩ :=
    exteriorAttained_smallPowerZeroEdge n hn Λ Cbg eta hΛ hCbg heta heta1
  obtain ⟨Uf,hUf,full⟩ := regionIIEpsilonPart2_fullBackground n hn Λ hΛ
  obtain ⟨Ud,hUd,domain⟩ := RiiOwnerA.riiBc_domain n hn Λ hΛ
  obtain ⟨Ub,hUb,bg⟩ := regionIIEpsilonPart2_backgroundData n hn Λ hΛ Cbg hCbg
  let U := min (Us/2) (min Uf (min Ud Ub))
  refine ⟨C,hC,U,lt_min (half_pos hUs) (lt_min hUf (lt_min hUd hUb)),Vs,hVs,?_⟩
  intro a ha V0 hV Op rp fp OV rV fV hBg O r f
  have cone {z : ℝ} (h : U ≤ z) : a ∈ Ico (-z) 0 := ⟨(neg_le_neg h).trans ha.1,ha.2⟩
  have has : a ∈ Ioo (-Us) 0 :=
    ⟨(neg_lt_neg (half_lt_self hUs)).trans_le (cone (min_le_left _ _)).1,ha.2⟩
  have heps : 0 < eps1 a := by
    apply one_div_pos.mpr (Real.logb_pos (by norm_num) ?_)
    rw [lt_div_iff₀ (abs_pos.mpr ha.2.ne),one_mul,abs_of_neg ha.2]
    linarith only [has.1,hUs1]
  obtain ⟨_,sol,_,agree,paper⟩ := full a (cone (by simp [U,min_le_iff])) V0 hV.1 Cbg Op rp fp OV rV fV hBg
  have dom := domain _ (b0c_sq_eq n hn) a (cone (by simp [U,min_le_iff]))
  have ph := regionIIEpsilonPart2_fullBackgroundPredicate hΛ hBg dom agree paper
  obtain ⟨_,axis,curve,ext⟩ := bg a (cone (by simp [U,min_le_iff])) V0 hV.1 O r f ph sol
  have center := ph.2.1
  rw [dom] at center
  exact ⟨min e (eps1 a),lt_min he heps,run a has V0 hV _ O r f ⟨sol,axis⟩ ext center curve⟩

end CriticalCollapse.Cond
