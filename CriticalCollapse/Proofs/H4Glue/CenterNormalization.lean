module

public import CriticalCollapse.Proofs.H4Glue.InitialJets
public import CriticalCollapse.Model.HawkingMass

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.H4Glue
open Set DoubleNull

/-- Graph node H4-RII, source-centre normalization (Definition 2.4;
BRANCH-ZERO L160–184): differentiate a centre trace tangentially,
using the frozen within-domain derivatives even at the initial corner. -/
theorem h4Rii_center_trace {uin u : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (B0.b0D uin)) (hu : u ∈ Ico uin 0) :
    HasDerivWithinAt (fun t => f (t,t))
      (partialU (B0.b0D uin) f (u,u)+partialV (B0.b0D uin) f (u,u))
      (Ico uin 0) u := by
  have hmap : MapsTo (fun t : ℝ => (t,t)) (Ico uin 0) (B0.b0D uin) :=
    fun t ht => ⟨ht.1,le_rfl,ht.2⟩
  have h := (hf (u,u) (hmap hu)).hasFDerivWithinAt.comp_hasDerivWithinAt (f := fun t : ℝ => (t,t)) u
    ((hasDerivWithinAt_id u (Ico uin 0)).prodMk (hasDerivWithinAt_id u (Ico uin 0))) hmap
  have he : fderivWithin ℝ f (B0.b0D uin) (u,u) (1,1) =
      partialU (B0.b0D uin) f (u,u)+partialV (B0.b0D uin) f (u,u) := by
    rw [show ((1,1):ℝ × ℝ)=(1,0)+(0,1) by ext <;> norm_num,map_add]
    rfl
  simpa only [Function.comp_def,he] using h

/-- Graph node H4-RII, source-centre normalization (Definition 2.4;
BRANCH-ZERO L160–184): the full centre datum follows from the four
SOL centre clauses and the five equations. Scalar and lapse normal
jets are derived rather than added as assumptions. -/
theorem h4Rii_centerData_of_normalized_solution {uin Λ : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} {a : ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ (B0.b0D uin) Ω r φ)
    (ha : ∀ u ∈ Ico uin 0, DifferentiableAt ℝ a u)
    (hrpos : ∀ p ∈ B0.b0D uin, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ u ∈ Ico uin 0,
      r (u,u)=0 ∧ hawkingMass Λ (B0.b0D uin) Ω r (u,u)=0 ∧
      φ (u,u)=a u ∧ partialV (B0.b0D uin) r (u,u)=1/2) :
    HasCenterData (B0.b0D uin) a Ω r φ := by
  let D := B0.b0D uin
  let I := Ico uin 0
  have hD := hsol.2.1
  have hΩ := hsol.2.2.1.differentiableOn (by norm_num)
  have hr := hsol.2.2.2.1.differentiableOn (by norm_num)
  have hφ := hsol.2.2.2.2.1.differentiableOn (by norm_num)
  have hΩpos := hsol.2.2.2.2.2.1
  have htrace_const {f : ℝ × ℝ → ℝ} (hf : DifferentiableOn ℝ f D)
      {b : ℝ} (he : ∀ t ∈ I, f (t,t)=b) {u : ℝ} (hu : u ∈ I) :
      partialU D f (u,u)+partialV D f (u,u)=0 := by
    have h := h4Rii_center_trace hf hu
    have heq : EqOn (fun t => f (t,t)) (fun _ => b) I := he
    have hh := (hasDerivWithinAt_const u I b).congr heq (he u hu)
    exact (h.derivWithin (uniqueDiffOn_Ico uin 0 u hu)).symm.trans
      (hh.derivWithin (uniqueDiffOn_Ico uin 0 u hu))
  have hru (u : ℝ) (hu : u ∈ I) : partialU D r (u,u)=-(1/2) := by
    have h := htrace_const hr (fun t ht => (hcentre t ht).1) hu
    rw [(hcentre u hu).2.2.2] at h
    linarith only [h]
  have hΩone (u : ℝ) (hu : u ∈ I) : Ω (u,u)=1 := by
    have hm := (hcentre u hu).2.1
    dsimp only [hawkingMass] at hm
    rw [(hcentre u hu).1,hru u hu,(hcentre u hu).2.2.2] at hm
    have hne := (hΩpos (u,u) ⟨hu.1,le_rfl,hu.2⟩).ne'
    field_simp at hm
    nlinarith only [hm]
  refine ⟨?_,?_⟩
  · intro p hp
    rcases eq_or_lt_of_le hp.2.1 with he | hlt
    · have heq : p=(p.1,p.1) := Prod.ext rfl he.symm
      rw [heq]
      have hz := (hcentre p.1 ⟨hp.1,hp.2.1.trans_lt hp.2.2⟩).1
      exact ⟨hz.ge,fun _ => rfl,fun _ => hz⟩
    · have hpos := hrpos p hp hlt
      exact ⟨hpos.le,fun hz => False.elim (hpos.ne' hz),fun he => False.elim (hlt.ne he)⟩
  · intro p hp he
    have heq : p=(p.1,p.1) := Prod.ext rfl he.symm
    rw [heq]
    let u := p.1
    have hu : u ∈ I := ⟨hp.1,hp.2.1.trans_lt hp.2.2⟩
    have hpu : (u,u) ∈ D := ⟨hu.1,le_rfl,hu.2⟩
    obtain ⟨hr0,hm0,hf0,hrv⟩ := hcentre u hu
    obtain ⟨hwave,hwr,_,_,hray⟩ := hsol.2.2.2.2.2.2 (u,u) hpu
    have hφeq : partialU D φ (u,u)=partialV D φ (u,u) := by
      rw [hr0,hru u hu,hrv] at hwave
      linarith only [hwave]
    have hφsum : partialU D φ (u,u)+partialV D φ (u,u)=deriv a u := by
      have h := h4Rii_center_trace hφ hu
      have heq : EqOn (fun t => φ (t,t)) a I := fun t ht => (hcentre t ht).2.2.1
      have hh := (ha u hu).hasDerivAt.hasDerivWithinAt.congr heq (heq hu)
      exact (h.derivWithin (uniqueDiffOn_Ico uin 0 u hu)).symm.trans
        (hh.derivWithin (uniqueDiffOn_Ico uin 0 u hu))
    have hrV := (Calc.contDiffOn_partialV hD
      (hsol.2.2.2.1.of_le (by norm_num : (2:WithTop ℕ∞) ≤ 4))).differentiableOn one_ne_zero
    have hrvsum := htrace_const hrV (fun t ht => (hcentre t ht).2.2.2) hu
    have hrVV : partialV D (partialV D r) (u,u)=0 := by
      rw [hr0] at hwr
      nlinarith only [hwr,hrvsum]
    have hΩsum := htrace_const hΩ hΩone hu
    have hinv : partialV D (fun q => (Ω q)⁻¹) (u,u) =
        -(Ω (u,u))⁻¹^2*partialV D Ω (u,u) := by
      have hh := ((hasDerivAt_inv (hΩpos (u,u) hpu).ne').comp_hasFDerivWithinAt (u,u)
        (hΩ (u,u) hpu).hasFDerivWithinAt).fderivWithin
        (hD (u,u) hpu)
      simpa only [partialV,Function.comp_def,smul_apply,smul_eq_mul,inv_pow] using
        congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1)) hh
    have hmul := partialV_mul (f := fun q => (Ω q)⁻¹) (g := partialV D r)
      (hD (u,u) hpu) ((hΩ (u,u) hpu).inv (hΩpos (u,u) hpu).ne') (hrV (u,u) hpu)
    rw [hmul,hinv,hr0,hrv,hrVV,hΩone u hu] at hray
    have hΩv : partialV D Ω (u,u)=0 := by norm_num at hray; linarith only [hray]
    refine ⟨hrv,hf0,?_,?_,hΩone u hu,?_,hΩv⟩ <;> linarith only [hφeq,hφsum,hΩsum,hΩv]

end CriticalCollapse.H4Glue
