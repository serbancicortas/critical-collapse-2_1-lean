module

public import CriticalCollapse.Proofs.BnChainA.JetAlgebra

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology GtCt14 Loc4Thm171

/-- Graph node BNC09-Rp-LOC#limit-c3, stationary prescribed fields
in the frozen jet carrier. -/
theorem bnc09RpLoc_jet_stationary (D : Set (ℝ × ℝ)) (k : ℕ) (f : ℝ × ℝ → ℝ) :
    UniformJetLimit k D (fun _ => f) f := by
  have hh (g : ℝ × ℝ → ℝ) : TendstoUniformlyOn (fun _ : ℕ => g) g atTop D := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro δ hδ
    exact Eventually.of_forall (fun _ _ _ => by simpa using hδ)
  induction k generalizing f with
  | zero => exact hh f
  | succ k ih => exact ⟨hh f,ih _,ih _⟩

/-- Graph node BNC09-Rp-LOC#limit-c3, constant coefficients in
the metric equations preserve all convergent jets. -/
theorem bnc09RpLoc_jet_const_mul {D : Set (ℝ × ℝ)} (hc : IsCompact D) (hu : UniqueDiffOn ℝ D)
    {k : ℕ} {fn : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hfn : ∀ n, ContDiffOn ℝ k (fn n) D) (hf : ContDiffOn ℝ k f D)
    (hl : UniformJetLimit k D fn f) (a : ℝ) :
    UniformJetLimit k D (fun n p => a*fn n p) (fun p => a*f p) :=
  bnc09RpLoc_jet_mul hc hu (fun _ => contDiffOn_const) hfn contDiffOn_const hf
    (bnc09RpLoc_jet_stationary D k (fun _ => a)) hl

/-- Graph node BNC09-Rp-LOC#limit-c3, actual lapse forcing
: scalar C3 convergence and log-lapse C2
convergence give convergence of the two forcing derivatives required
by the pure third-derivative transports. -/
theorem bnc09RpLoc_lapse_forcing_jet_limit {D : Set (ℝ × ℝ)}
    (hc : IsCompact D) (hu : UniqueDiffOn ℝ D) (Λ : ℝ)
    {ωn φn : ℕ → ℝ × ℝ → ℝ} {ω φ : ℝ × ℝ → ℝ}
    (hwn : ∀ n, ContDiffOn ℝ 2 (ωn n) D) (hpn : ∀ n, ContDiffOn ℝ 3 (φn n) D)
    (hw : ContDiffOn ℝ 2 ω D) (hp : ContDiffOn ℝ 3 φ D)
    (lw : UniformJetLimit 2 D ωn ω) (lp : UniformJetLimit 3 D φn φ) :
    UniformJetLimit 2 D
      (fun n p => -(partialU D (φn n) p*partialV D (φn n) p)+Λ/2*Real.exp (ωn n p))
      (fun p => -(partialU D φ p*partialV D φ p)+Λ/2*Real.exp (ω p)) := by
  have pu := fun n => Calc.contDiffOn_partialU hu (hpn n)
  have pv := fun n => Calc.contDiffOn_partialV hu (hpn n)
  have cu := Calc.contDiffOn_partialU hu hp
  have cv := Calc.contDiffOn_partialV hu hp
  have prod := bnc09RpLoc_jet_mul hc hu pu pv cu cv lp.2.1 lp.2.2
  have neg := bnc09RpLoc_jet_const_mul hc hu (fun n => (pu n).mul (pv n))
    (cu.mul cv) prod (-1)
  have exp := bnc09RpLoc_jet_exp hc hu hwn hw lw
  have scaled := bnc09RpLoc_jet_const_mul hc hu (fun n => (hwn n).exp) hw.exp exp (Λ/2)
  simpa only [neg_one_mul] using bnc09RpLoc_jet_add hu
    (fun n => contDiffOn_const.mul ((pu n).mul (pv n)))
    (fun n => contDiffOn_const.mul (hwn n).exp)
    (contDiffOn_const.mul (cu.mul cv)) (contDiffOn_const.mul hw.exp) neg scaled

/-- Graph node BNC09-Rp-LOC#limit-c3, actual radius forcing
: the convergent C3 lapse and C3 radius jets
give all forcing derivatives needed for the fourth radius transports. -/
theorem bnc09RpLoc_radius_forcing_jet_limit {D : Set (ℝ × ℝ)}
    (hc : IsCompact D) (hu : UniqueDiffOn ℝ D) (Λ : ℝ)
    {ωn rn : ℕ → ℝ × ℝ → ℝ} {ω r : ℝ × ℝ → ℝ}
    (hwn : ∀ n, ContDiffOn ℝ 3 (ωn n) D) (hrn : ∀ n, ContDiffOn ℝ 3 (rn n) D)
    (hw : ContDiffOn ℝ 3 ω D) (hr : ContDiffOn ℝ 3 r D)
    (lw : UniformJetLimit 3 D ωn ω) (lr : UniformJetLimit 3 D rn r) :
    UniformJetLimit 3 D (fun n p => Λ/2*Real.exp (ωn n p)*rn n p)
      (fun p => Λ/2*Real.exp (ω p)*r p) := by
  have exp := bnc09RpLoc_jet_exp hc hu hwn hw lw
  have scaled := bnc09RpLoc_jet_const_mul hc hu (fun n => (hwn n).exp) hw.exp exp (Λ/2)
  exact bnc09RpLoc_jet_mul hc hu (fun n => contDiffOn_const.mul (hwn n).exp) hrn
    (contDiffOn_const.mul hw.exp) hr scaled lr

end CriticalCollapse.BnChainA
