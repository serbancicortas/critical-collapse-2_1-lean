module

public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.SharpAttained
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.FullBackground
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.Background

public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.TerminalRangeLapse

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 BdFam BnChainA DoubleNull Elem GammaCe Gcc258 Geom Gt36
  LocRi191 NCData P66ExtA Prio10 RrChainA RrChainC RrChainD Rrx294

/-- The supplied frozen background gives the estimates on the full physical chart
of each compatible attained development, with a cutoff chosen after the background. -/
theorem exteriorFrozen_sharpZeroEdge_on_development (n : ℕ) (hn : 4 ≤ n) {Λ Cbg eta : ℝ}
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
        ∀ u ∈ Icc uIn t, 
          |bondiGammabar PT rOut (u,0) - bondiGammabar (b0P n uIn V0) rb (u,0)| ≤ C*eps*|u|^(2-eta) ∧
          |partialU PT φOut (u,0) - (1-eps)*partialU (b0P n uIn V0) φb (u,0)| ≤
            C*eps*|u|^(1-b0alpha n-eta) := by
  obtain ⟨C,hC,Vs,hVs,Us,hUs,hUs1,e,he,_,run⟩ :=
    exteriorAttained_sharpZeroEdge n hn Λ Cbg eta hΛ hCbg heta heta1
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

/-- Ray-u on each terminal interval contained in the small-power range.
The full-cone background supplies all three asymptotic rows in the Ray-u estimate. -/
theorem exteriorFrozen_fullRangeLapse {n : ℕ} (hn : 4 ≤ n) {Λ Cbg B η : ℝ}
    (hΛ : Λ < 0) (hBgPos : 0 < Cbg) (hB : 0 ≤ B) (hη : η ∈ Ioc 0 ((2-b0alpha n)/4)) :
    ∃ U VStar e Cω Cη : ℝ, 0 < U ∧ 0 < VStar ∧ 0 < e ∧ 0 < Cω ∧ 0 < Cη ∧
      ∀ a ∈ Ico (-U) 0, ∀ V₀ ∈ Ioc 0 VStar, ∀ Op rp fp OV rV fV : ℝ × ℝ → ℝ,
      IsSection3to5Background n (b0c n) Λ a V₀ Cbg Op rp fp OV rV fV →
      let DB := b0P n a V₀
      let r := fun p : ℝ × ℝ => if p.2 < 0 then rp (p.1,-|p.2|^(2*(n:ℝ))) else rV p
      let φ := fun p : ℝ × ℝ => if p.2 < 0 then fp (p.1,-|p.2|^(2*(n:ℝ))) else fV p
      ∀ ε ∈ Ioo 0 e, let t := uEps ε
      ∀ (PT : Set (ℝ × ℝ)) (Oe re fe : ℝ × ℝ → ℝ),
      IsDoubleNullSolution 3 Λ PT Oe re fe →
      (∀ u ∈ Icc a t, (u,0) ∈ PT) →
      re (t,0) = rV (t,0) → Oe (t,0) = |t|^(-(ε*(b0c n)^2*(2-ε)))*OV (t,0) →
      (∀ u ∈ Icc a t, 
        |bondiGammabar PT re (u,0)-bondiGammabar DB r (u,0)| ≤ B*ε*|u|^(2-η) ∧
        |partialU PT fe (u,0)-(1-ε)*partialU DB φ (u,0)| ≤ B*ε*|u|^(1-b0alpha n-η)) →
      ∀ u ∈ Icc a t, 
        |Real.log (Oe (u,0))-Real.log (OV (u,0))| ≤ Cω*ε*(1+Real.log (1/|u|)) ∧
        Cω*ε*(1+Real.log (1/|u|)) ≤ Cη*ε*|u|^(-η) := by
  obtain ⟨Ul,Vs,L,hUl,hVs,_,leading⟩ := exteriorComparison_backgroundScalarEdge n hn hΛ
  let A := max 4 (max Cbg L)
  have hA : 4 ≤ A := le_max_left _ _
  obtain ⟨Ur,e,Cω,Cη,hUr,_,he,_,hCω,hCη,ray⟩ := exteriorComparison_logLapse_from_edge hn hA hB hη
  obtain ⟨Ud,hUd,dom⟩ := RiiOwnerA.riiBc_domain n hn Λ hΛ
  let U := min Ur (min Ul Ud)
  refine ⟨U,Vs,e,Cω,Cη,lt_min hUr (lt_min hUl hUd),hVs,he,hCω,hCη,?_⟩
  intro a ha V₀ hV Op rp fp OV rV fV hBg DB r φ ε hε t PT Oe re fe hs line hr hΩ edge u hu
  have cone {z : ℝ} (h : U ≤ z) : a ∈ Ico (-z) 0 := ⟨(neg_le_neg h).trans ha.1,ha.2⟩
  let O := fun p : ℝ × ℝ => if p.2 < 0 then 2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1)*Op (p.1,-|p.2|^(2*(n:ℝ))) else OV p
  obtain ⟨full,sol,eO,er,ef,center,_⟩ := exteriorBackground_fullLift hn hΛ ha.2 hV.1 hBg
    (dom _ (b0c_sq_eq n hn) a (cone (by simp [U,min_le_iff])))
  rw [full] at sol
  have sol' : IsDoubleNullSolution 3 Λ DB O r φ := sol
  have asym := leading a (cone (by simp [U,min_le_iff])) V₀ hV O r φ sol' center
  have rows := exteriorFinite_exteriorRows hV.1 hBg (eO.mono subset_union_right)
    (er.mono subset_union_right) (ef.mono subset_union_right)
  have ht : t < 0 := uEps_neg hε.1
  have hl (x : ℝ) (hx : x ∈ Icc u t) : x ∈ Icc a t := ⟨hu.1.trans hx.1,hx.2⟩
  have zeroE (x : ℝ) (hx : x ∈ Icc a t) : (x,0) ∈ regionExt a V₀ := ⟨hx.1,hx.2.trans_lt ht,le_rfl,hV.1.le⟩
  have sub : regionExt a V₀ ⊆ DB := by
    intro p hp
    exact ⟨hp.1,hp.2.1,(b0Vchart_neg hp.2.1).le.trans hp.2.2.1,hp.2.2.2⟩
  have Cb : Cbg ≤ A := le_max_of_le_right (le_max_left _ _)
  have cl : L ≤ A := le_max_of_le_right (le_max_right _ _)
  have bound := ray (a := u) (b := t) ((cone (min_le_left _ _)).1.trans hu.1) hu.2 ht
    ⟨hε.1.le,hε.2.le⟩ sol' hs (fun x hx => ⟨sub (zeroE x (hl x hx)),line x (hl x hx)⟩) (by
      intro x hx
      have hp := zeroE x (hl x hx)
      obtain ⟨_,_,_,_,_,_,rv,ru,_⟩ := rows (x,0) hp
      have ex := Model2.partialU_subset sub (CovRootA.uniqueDiffOn_regionExt hV.1) hp
        (sol'.2.2.2.1.differentiableOn (by decide) _ (sub hp))
      have hx0 := hx.2.trans_lt ht
      change |r (x,0)+x/2| ≤ _ at rv
      change |partialU (regionExt a V₀) r (x,0)+1/2| ≤ _ at ru
      rw [ex] at ru
      refine ⟨?_,ru.trans (mul_le_mul_of_nonneg_right Cb (by positivity)),
        (asym x ⟨(hl x hx).1,hx0⟩).trans (mul_le_mul_of_nonneg_right cl (by positivity))⟩
      rw [abs_of_neg hx0,neg_div,sub_neg_eq_add]
      simpa only [abs_of_neg hx0] using rv.trans (mul_le_mul_of_nonneg_right Cb (by positivity)))
    (fun x hx => edge x (hl x hx))
    (by simpa only [r,lt_irrefl,ite_false] using hr) (by simpa only [O,lt_irrefl,ite_false] using hΩ)
  simpa only [O,lt_irrefl,ite_false] using bound u ⟨le_rfl,hu.2⟩

end CriticalCollapse.Cond
