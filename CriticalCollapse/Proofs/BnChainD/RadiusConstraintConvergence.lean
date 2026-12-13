module

public import CriticalCollapse.Proofs.BnChainD.MetricJetConvergence
public import CriticalCollapse.Proofs.GtMisc.Raychaudhuri
public import CriticalCollapse.Proofs.GGGou2.FormalRelations

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.BnChainD
open Set Filter Topology GtCt14 Loc4b GGGou2

/-- Graph node BNC09-06: the actual frozen
wave and Raychaudhuri equations upgrade C2 convergence of the same
radius, log-lapse and scalar to C3 convergence of the radius.
All ordered third radius derivatives follow from first jets of the
second-derivative equations. No third-radius edge limit is assumed.
Only the source C2 solution class is required at the corner. -/
theorem bnc0906_radius_c3_from_constraints {D : Set (ℝ × ℝ)} {Λ : ℝ}
    (hK : IsCompact D) (hcl : D ⊆ closure (interior D))
    {ωn rn φn : ℕ → ℝ × ℝ → ℝ} {ω r φ : ℝ × ℝ → ℝ}
    (hs : ∀ n, IsDoubleNullSolution 2 Λ D
      (fun p => Real.exp (ωn n p)) (rn n) (φn n))
    (hbase : IsDoubleNullSolution 2 Λ D (fun p => Real.exp (ω p)) r φ)
    (lω : UniformJetLimit 2 D ωn ω)
    (lr : UniformJetLimit 2 D rn r)
    (lφ : UniformJetLimit 2 D φn φ) :
    UniformJetLimit 3 D rn r := by
  have hu := hbase.2.1
  have cw {w R P : ℝ × ℝ → ℝ}
      (h : IsDoubleNullSolution 2 Λ D (fun p => Real.exp (w p)) R P) :
      ContDiffOn ℝ 2 w D := by
    have hh := h.2.2.1.log (fun p _ => (Real.exp_pos (w p)).ne')
    have he : (fun p => Real.log (Real.exp (w p)))=w := by
      funext p
      exact Real.log_exp _
    rw [he] at hh
    exact hh
  have cwn := fun n => cw (hs n)
  have cw₀ := cw hbase
  have crn (n : ℕ) : ContDiffOn ℝ 2 (rn n) D := (hs n).2.2.2.1.of_le (by norm_num)
  have cr : ContDiffOn ℝ 2 r D := hbase.2.2.2.1.of_le (by norm_num)
  have cpn := fun n => (hs n).2.2.2.2.1
  have cp := hbase.2.2.2.2.1
  have lower {fn : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
      (hl : UniformJetLimit 2 D fn f) : UniformJetLimit 1 D fn f :=
    ⟨hl.1,hl.2.1.1,hl.2.2.1⟩
  have cpd {f : ℝ × ℝ → ℝ} (cf : ContDiffOn ℝ 2 f D) (b : Bool) :
      ContDiffOn ℝ 1 (pd D b f) D := by
    cases b
    · exact Calc.contDiffOn_partialV hu cf
    · exact Calc.contDiffOn_partialU hu cf
  have lpd {fn : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
      (hl : UniformJetLimit 2 D fn f) (b : Bool) :
      UniformJetLimit 1 D (fun n => pd D b (fn n)) (pd D b f) := by
    cases b
    · exact hl.2.2
    · exact hl.2.1
  have pure (b : Bool) : UniformJetLimit 1 D
      (fun n => pd D b (pd D b (rn n))) (pd D b (pd D b r)) := by
    have first := BnChainA.bnc09RpLoc_jet_mul hK hu
      (fun n => cpd (cwn n) b) (fun n => cpd (crn n) b)
      (cpd cw₀ b) (cpd cr b) (lpd lω b) (lpd lr b)
    have square := BnChainA.bnc09RpLoc_jet_mul hK hu
      (fun n => cpd (cpn n) b) (fun n => cpd (cpn n) b)
      (cpd cp b) (cpd cp b) (lpd lφ b) (lpd lφ b)
    have second := BnChainA.bnc09RpLoc_jet_mul hK hu
      (fun n => (crn n).of_le (by norm_num))
      (fun n => (cpd (cpn n) b).mul (cpd (cpn n) b))
      (cr.of_le (by norm_num)) ((cpd cp b).mul (cpd cp b)) (lower lr) square
    have negative := BnChainA.bnc09RpLoc_jet_const_mul hK hu
      (fun n => ((crn n).of_le (by norm_num)).mul
        ((cpd (cpn n) b).mul (cpd (cpn n) b)))
      ((cr.of_le (by norm_num)).mul ((cpd cp b).mul (cpd cp b))) second (-1)
    have result := BnChainA.bnc09RpLoc_jet_add hu
      (fun n => (cpd (cwn n) b).mul (cpd (crn n) b))
      (fun n => contDiffOn_const.mul (((crn n).of_le (by norm_num)).mul
        ((cpd (cpn n) b).mul (cpd (cpn n) b))))
      ((cpd cw₀ b).mul (cpd cr b))
      (contDiffOn_const.mul ((cr.of_le (by norm_num)).mul
        ((cpd cp b).mul (cpd cp b)))) first negative
    have equation {w R P : ℝ × ℝ → ℝ}
        (h : IsDoubleNullSolution 2 Λ D (fun p => Real.exp (w p)) R P) :
        EqOn (fun p => pd D b w p*pd D b R p+
          (-1)*(R p*(pd D b P p*pd D b P p))) (pd D b (pd D b R)) D := by
      intro p hp
      have he := GtMisc.gt22_pureRadius_equations h hp
      have el : (fun q => Real.log (Real.exp (w q)))=w := by
        funext q
        exact Real.log_exp _
      rw [el] at he
      cases b <;> simp only [pd,ite_true,Bool.false_eq_true,ite_false] <;> nlinarith [he.1,he.2]
    exact BnChainA.bnc09RpLoc_jet_congr result (fun n => equation (hs n)) (equation hbase)
  have exponential := BnChainA.bnc09RpLoc_jet_exp hK hu
    (fun n => (cwn n).of_le (by norm_num)) (cw₀.of_le (by norm_num)) (lower lω)
  have product := BnChainA.bnc09RpLoc_jet_mul hK hu
    (fun n => ((cwn n).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).exp)
    (fun n => (crn n).of_le (by norm_num))
    ((cw₀.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).exp)
    (cr.of_le (by norm_num)) exponential (lower lr)
  have scaled := BnChainA.bnc09RpLoc_jet_const_mul hK hu
    (fun n => (((cwn n).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).exp).mul
      ((crn n).of_le (by norm_num)))
    (((cw₀.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).exp).mul
      (cr.of_le (by norm_num))) product (Λ/2)
  have equation {w R P : ℝ × ℝ → ℝ}
      (h : IsDoubleNullSolution 2 Λ D (fun p => Real.exp (w p)) R P) :
      EqOn (fun p => (Λ/2)*(Real.exp (w p)*R p)) (partialU D (partialV D R)) D := by
    intro p hp
    linarith [(h.2.2.2.2.2.2 p hp).2.1]
  have mixed := BnChainA.bnc09RpLoc_jet_congr scaled (fun n => equation (hs n)) (equation hbase)
  have commute {R : ℝ × ℝ → ℝ} (cR : ContDiffOn ℝ 2 R D) :
      EqOn (partialU D (partialV D R)) (partialV D (partialU D R)) D := by
    intro p hp
    have he := wordPartial_eq_canonical hu hcl [false,true] cR (by simp) hp
    simpa [wordPartial,Function.iterate_succ_apply] using he.symm
  have reverse := BnChainA.bnc09RpLoc_jet_congr mixed (fun n => commute (crn n)) (commute cr)
  exact ⟨lr.1,⟨lr.2.1.1,pure true,reverse⟩,⟨lr.2.2.1,mixed,pure false⟩⟩

end CriticalCollapse.BnChainD
