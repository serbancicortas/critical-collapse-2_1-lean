module

public import CriticalCollapse.Proofs.CovRootA.Chart
public import CriticalCollapse.Proofs.Model2.DiffeoOf
public import CriticalCollapse.Proofs.DoubleNull.GT32
public import CriticalCollapse.Proofs.Mono.Monotone

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainA

open Set Filter Topology B0 B0x287 DoubleNull Elem

/-- Graph node B0-SOL (BRANCH-ZERO L.8-10,L.386-404): the exact
negative-side coordinate change transports the full frozen solution and both
radius derivatives, with the source lapse Jacobian. This applies at the centre
and initial edge using within-domain derivatives. The inverse chart fields are
written explicitly, so they can be pasted to the REG41-selected fields. -/
theorem negativeChart_transport {n : ℕ} (hn : 4 ≤ n) {Λ uIn : ℝ}
    (huIn : uIn < 0) {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (b0D uIn) Ω r φ) :
    let w : ℝ × ℝ → ℝ × ℝ := fun q => (q.1,b0vOfV n q.2)
    let J : ℝ × ℝ → ℝ := fun q => 2*(n : ℝ)*|q.2|^(2*(n : ℝ)-1)
    let ΩV : ℝ × ℝ → ℝ := fun q => J q*Ω (w q)
    let rV : ℝ × ℝ → ℝ := fun q => r (w q)
    let φV : ℝ × ℝ → ℝ := fun q => φ (w q)
    let E := toUV n '' b0D uIn
    IsDoubleNullSolution 3 Λ E ΩV rV φV ∧
    (∀ p ∈ b0D uIn,
      paperLapse n ΩV p = Ω p ∧ rV (toUV n p) = r p ∧ φV (toUV n p) = φ p) ∧
    ∀ p ∈ b0D uIn,
      partialU E rV (toUV n p) = partialU (b0D uIn) r p ∧
      partialV E rV (toUV n p) = J (toUV n p)*partialV (b0D uIn) r p := by
  dsimp only
  let I := Ico uIn 0
  let g := b0VGamma n
  let gi := Function.invFunOn g I
  let Jset := g '' I
  let E := toUV n '' b0D uIn
  let w : ℝ × ℝ → ℝ × ℝ := fun q => (q.1,b0vOfV n q.2)
  let J : ℝ × ℝ → ℝ := fun q => 2*(n : ℝ)*|q.2|^(2*(n : ℝ)-1)
  let ΩV : ℝ × ℝ → ℝ := fun q => J q*Ω (w q)
  let rV : ℝ × ℝ → ℝ := fun q => r (w q)
  let φV : ℝ × ℝ → ℝ := fun q => φ (w q)
  have hnt : I.Nontrivial :=
    ⟨uIn,⟨le_rfl,huIn⟩,uIn/2,⟨by linarith,by linarith⟩,by linarith⟩
  have hgC : ContDiffOn ℝ 4 g I := by
    intro u hu
    exact ((Real.contDiffAt_rpow_const_of_ne (abs_pos.mpr hu.2.ne).ne').comp u
      (contDiffAt_id.abs hu.2.ne)).neg.contDiffWithinAt
  have hgD (u : ℝ) (hu : u ∈ I) : derivWithin g I u = deriv g u :=
    ((CovRootA.centreChartJacobian hn hu.2).2.1.hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Ico uIn 0 u hu)
  have hgPos : ∀ u ∈ I, 0 < derivWithin g I u := by
    intro u hu
    rw [hgD u hu]
    obtain ⟨hJ,_,hJac⟩ := CovRootA.centreChartJacobian hn hu.2
    change 0 < deriv (b0VGamma n) u
    nlinarith
  have hg := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos
    ordConnected_Ico hnt hgC (by norm_num) hgPos
  have hid : IsIncrDiffeoOn 4 (fun u : ℝ => u) (fun u : ℝ => u) I I :=
    { ordConnected := ordConnected_Ico
      ordConnected' := ordConnected_Ico
      nontrivial := hnt
      mapsTo := fun _ h => h
      mapsTo_inv := fun _ h => h
      leftInvOn := fun _ _ => rfl
      rightInvOn := fun _ _ => rfl
      contDiffOn := contDiffOn_id
      contDiffOn_inv := contDiffOn_id
      strictMonoOn := fun _ _ _ _ h => h }
  have hR : IsNullReparam 4 (fun u : ℝ => u) (fun u : ℝ => u)
      g gi I I I Jset (b0D uIn) E :=
    ⟨hid,hg,fun p hp => ⟨⟨hp.1,hp.2.1.trans_lt hp.2.2⟩,
      ⟨hp.1.trans hp.2.1,hp.2.2⟩⟩,rfl⟩
  have hw : ∀ p ∈ b0D uIn, w (toUV n p) = p := by
    intro p hp
    exact Prod.ext rfl (b0vOfV_b0Vchart hn hp.2.2)
  have hr : ∀ p ∈ b0D uIn, rV (p.1,g p.2) = r p := by
    intro p hp
    change r (w (toUV n p)) = r p
    rw [hw p hp]
  have hφ : ∀ p ∈ b0D uIn, φV (p.1,g p.2) = φ p := by
    intro p hp
    change φ (w (toUV n p)) = φ p
    rw [hw p hp]
  have hJg (p : ℝ × ℝ) (hp : p ∈ b0D uIn) :
      0 < J (toUV n p) ∧ J (toUV n p)*derivWithin g I p.2 = 1 := by
    have hh := CovRootA.centreChartJacobian hn hp.2.2
    rw [hgD p.2 (hR.sub hp).2]
    exact ⟨hh.1,hh.2.2⟩
  have hId (p : ℝ × ℝ) (hp : p ∈ b0D uIn) :
      derivWithin (fun u : ℝ => u) I p.1 = 1 :=
    (hasDerivWithinAt_id _ _).derivWithin (uniqueDiffOn_Ico uIn 0 _ (hR.sub hp).1)
  have hΩ : ∀ p ∈ b0D uIn,
      ΩV (p.1,g p.2) = Ω p /
        (derivWithin (fun u : ℝ => u) I p.1*derivWithin g I p.2) := by
    intro p hp
    rw [hId p hp,one_mul]
    apply (eq_div_iff (hgPos p.2 (hR.sub hp).2).ne').2
    change (J (toUV n p)*Ω (w (toUV n p)))*derivWithin g I p.2 = Ω p
    rw [hw p hp]
    calc
      _ = Ω p*(J (toUV n p)*derivWithin g I p.2) := by ring
      _ = Ω p := by rw [(hJg p hp).2,mul_one]
  have hsV := (isDoubleNullSolution_reparam_iff hR hr hφ hΩ).mpr hs
  refine ⟨hsV,?_,?_⟩
  · intro p hp
    refine ⟨?_,hr p hp,hφ p hp⟩
    change J (toUV n p)*Ω (w (toUV n p)) / J (toUV n p) = Ω p
    rw [hw p hp]
    exact mul_div_cancel_left₀ _ (hJg p hp).1.ne'
  · intro p hp
    have hder := partials_r_of_reparam hR (by norm_num) hs.2.1
      (hs.2.2.2.1.of_le (by norm_num)) hr hp
    have hInv := hg.derivWithin_inv_mul (by norm_num) (hR.sub hp).2
    have hEqInv : derivWithin gi Jset (g p.2) = J (toUV n p) := by
      apply mul_right_cancel₀ (hgPos p.2 (hR.sub hp).2).ne'
      exact hInv.trans (hJg p hp).2.symm
    have hi : derivWithin (fun u : ℝ => u) I p.1 = 1 := hId p hp
    rw [hi,one_mul] at hder
    rw [hEqInv] at hder
    exact hder

end CriticalCollapse.B0ChainA
