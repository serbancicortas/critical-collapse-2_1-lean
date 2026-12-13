module

public import Mathlib
public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Model.HawkingMass
public import CriticalCollapse.Model.CenterLine
public import CriticalCollapse.Proofs.DoubleNull.Reparam

@[expose] public section

/-!
# GT-32: covariance of the system under null reparametrisation

Graph node GT-32, stated for the frozen
`IsDoubleNullSolution`, `partialV` and `hawkingMass`.
-/

namespace CriticalCollapse
namespace DoubleNull

open Set

/-- Regular centre `RC(D)` relative to a centre set `Γ` (WCC2 l.538):
`r = 0` on `Γ ∩ D`, `r > 0` on `D ∖ Γ`, and `m = 0` on `Γ ∩ D`. -/
def HasRegularCentreOn (Λ : ℝ) (D Γ : Set (ℝ × ℝ)) (Ω2 r : ℝ × ℝ → ℝ) : Prop :=
  (∀ p ∈ D ∩ Γ, r p = 0) ∧ (∀ p ∈ D \ Γ, 0 < r p) ∧
    (∀ p ∈ D ∩ Γ, hawkingMass Λ D Ω2 r p = 0)

/-- `D` is a past set of the ambient set `S` for the order `q ≤ p ⇔ q.1 ≤ p.1 ∧ q.2 ≤ p.2`
(the same clause as in the frozen `IsDevelopment`). -/
def IsPastSetIn (D S : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ D, ∀ q ∈ S, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ D

variable {f fi g gi : ℝ → ℝ} {I I' J J' : Set ℝ} {Db D : Set (ℝ × ℝ)}
  {Ω2b rb φb Ω2 r φ : ℝ × ℝ → ℝ}

/-- First partials of `r` under the reparametrisation, at `F q = (f q.1, g q.2)`. -/
lemma partials_r_of_reparam {k : ℕ} (R : IsNullReparam (k + 1) f fi g gi I I' J J' Db D)
    (hk1 : 1 ≤ k) (hUb : UniqueDiffOn ℝ Db) (hrc : ContDiffOn ℝ 1 rb Db)
    (hr : ∀ q ∈ Db, r (f q.1, g q.2) = rb q) {q : ℝ × ℝ} (hq : q ∈ Db) :
    partialU D r (f q.1, g q.2) = derivWithin fi I' (f q.1) * partialU Db rb q ∧
    partialV D r (f q.1, g q.2) = derivWithin gi J' (g q.2) * partialV Db rb q := by
  have hm : 1 ≤ k + 1 := by omega
  have hU := R.uniqueDiffOn_image hm hUb
  obtain ⟨hp, hGF⟩ := R.mem_image hq
  have hPp := partials_of_reparam R hk1 hU hp
  have heqon : EqOn r (fun x => rb (fi x.1, gi x.2)) D := by
    intro x hx
    obtain ⟨h1, h2, -, -⟩ := R.mem hx
    have := hr _ h1
    dsimp only at this
    rw [h2] at this
    exact this
  have hd : DifferentiableWithinAt ℝ rb Db (fi (f q.1, g q.2).1, gi (f q.1, g q.2).2) := by
    dsimp only; rw [hGF]; exact differentiableWithinAt_of_contDiffOn hrc (by norm_num) hq
  obtain ⟨-, hu, hv⟩ := hPp.1 hd
  dsimp only at hu hv
  rw [hGF] at hu hv
  exact ⟨(partialU_congr heqon hp).trans hu, (partialV_congr heqon hp).trans hv⟩

/-- GT-32, the solution clause: the unbarred fields solve the system (in the class `C^k`) iff the
barred ones do. -/
theorem isDoubleNullSolution_reparam_iff {k : ℕ} {Λ : ℝ}
    (R : IsNullReparam (k + 1) f fi g gi I I' J J' Db D)
    (hr : ∀ q ∈ Db, r (f q.1, g q.2) = rb q) (hφ : ∀ q ∈ Db, φ (f q.1, g q.2) = φb q)
    (hΩ : ∀ q ∈ Db, Ω2 (f q.1, g q.2) = Ω2b q / (derivWithin f I q.1 * derivWithin g J q.2)) :
    IsDoubleNullSolution k Λ D Ω2 r φ ↔ IsDoubleNullSolution k Λ Db Ω2b rb φb := by
  have hm : 1 ≤ k + 1 := by omega
  obtain ⟨hr', hφ', hΩ'⟩ := fields_eq_of_reparam_symm R hm hr hφ hΩ
  exact ⟨isDoubleNullSolution_of_reparam R.symm hr' hφ' hΩ',
    isDoubleNullSolution_of_reparam R hr hφ hΩ⟩

/-- GT-32, the class clause: `Ω² ∈ C^k`, `r ∈ C^{k+1}`, `φ ∈ C^k` is preserved in both
directions by `C^{k+1}` gauge maps. -/
theorem contDiff_reparam_iff {k : ℕ} (R : IsNullReparam (k + 1) f fi g gi I I' J J' Db D)
    (hr : ∀ q ∈ Db, r (f q.1, g q.2) = rb q) (hφ : ∀ q ∈ Db, φ (f q.1, g q.2) = φb q)
    (hΩ : ∀ q ∈ Db, Ω2 (f q.1, g q.2) = Ω2b q / (derivWithin f I q.1 * derivWithin g J q.2)) :
    (ContDiffOn ℝ k Ω2 D ∧ ContDiffOn ℝ (k + 1 : ℕ) r D ∧ ContDiffOn ℝ k φ D) ↔
      (ContDiffOn ℝ k Ω2b Db ∧ ContDiffOn ℝ (k + 1 : ℕ) rb Db ∧ ContDiffOn ℝ k φb Db) := by
  have hm : 1 ≤ k + 1 := by omega
  obtain ⟨hr', hφ', hΩ'⟩ := fields_eq_of_reparam_symm R hm hr hφ hΩ
  exact ⟨fun h => contDiff_of_reparam R.symm hr' hφ' hΩ' h.1 h.2.1 h.2.2,
    fun h => contDiff_of_reparam R hr hφ hΩ h.1 h.2.1 h.2.2⟩

/-- GT-32, the mass and sign clauses: for a solution, `m` is a scalar,
`m(f ū, g v̄) = m̄(ū, v̄)`, and the sign of `∂_v r` is preserved. -/
theorem hawkingMass_sign_reparam {k : ℕ} {Λ : ℝ}
    (R : IsNullReparam (k + 1) f fi g gi I I' J J' Db D)
    (hr : ∀ q ∈ Db, r (f q.1, g q.2) = rb q) (hφ : ∀ q ∈ Db, φ (f q.1, g q.2) = φb q)
    (hΩ : ∀ q ∈ Db, Ω2 (f q.1, g q.2) = Ω2b q / (derivWithin f I q.1 * derivWithin g J q.2))
    (hsol : IsDoubleNullSolution k Λ Db Ω2b rb φb) {q : ℝ × ℝ} (hq : q ∈ Db) :
    hawkingMass Λ D Ω2 r (f q.1, g q.2) = hawkingMass Λ Db Ω2b rb q ∧
      SignType.sign (partialV D r (f q.1, g q.2)) = SignType.sign (partialV Db rb q) := by
  obtain ⟨hk, hUb, -, hrc, -, hΩpos, -⟩ := hsol
  have hm : 1 ≤ k + 1 := by omega
  have hk1 : 1 ≤ k := by omega
  have hrc1 : ContDiffOn ℝ 1 rb Db := hrc.of_le (by exact_mod_cast (by omega : 1 ≤ k + 1))
  obtain ⟨hu, hv⟩ := partials_r_of_reparam R hk1 hUb hrc1 hr hq
  obtain ⟨hp, hGF⟩ := R.mem_image hq
  obtain ⟨-, -, hp1, hp2⟩ := R.mem hp
  have a0 := R.hf.symm.derivWithin_pos hm hp1
  have b0 := R.hg.symm.derivWithin_pos hm hp2
  dsimp only at hp1 hp2 a0 b0
  have hF := fields_eq_of_reparam R hm hr hφ hΩ hp
  dsimp only at hF
  rw [hGF] at hF
  have hΩ0 := (hΩpos q hq).ne'
  refine ⟨?_, ?_⟩
  · simp only [hawkingMass]
    rw [hu, hv, hF.1, hF.2.2]
    field_simp
  · rw [hv, sign_mul, sign_pos b0, one_mul]

/-- GT-32, the past-set clause: for an ambient barred set `S ⊆ I × J`, `Db` is a past set of `S`
iff `D = (f × g)(Db)` is a past set of `(f × g)(S)`. -/
theorem isPastSetIn_reparam_iff {m : ℕ} (R : IsNullReparam m f fi g gi I I' J J' Db D)
    {S : Set (ℝ × ℝ)} (hS : S ⊆ I ×ˢ J) :
    IsPastSetIn D ((fun q => (f q.1, g q.2)) '' S) ↔ IsPastSetIn Db S := by
  constructor
  · intro h p hp q hqS h1 h2
    have hpI := R.sub hp
    have hqI := hS hqS
    have hFq : (f q.1, g q.2) ∈ D := by
      refine h _ (R.mem_image hp).1 _ ⟨q, hqS, rfl⟩ ?_ ?_
      · exact R.hf.strictMonoOn.monotoneOn hqI.1 hpI.1 h1
      · exact R.hg.strictMonoOn.monotoneOn hqI.2 hpI.2 h2
    rw [R.image] at hFq
    obtain ⟨q', hq', he⟩ := hFq
    rwa [← R.injOn (R.sub hq') hqI he]
  · rintro h _ hp _ ⟨q, hqS, rfl⟩ h1 h2
    rw [R.image] at hp ⊢
    obtain ⟨p, hpb, rfl⟩ := hp
    have hpI := R.sub hpb
    have hqI := hS hqS
    refine ⟨q, h p hpb q hqS ?_ ?_, rfl⟩
    · exact (R.hf.strictMonoOn.le_iff_le hqI.1 hpI.1).1 h1
    · exact (R.hg.strictMonoOn.le_iff_le hqI.2 hpI.2).1 h2

/-- GT-32, the regular-centre clause: for a solution and a barred centre set `Γb ⊆ I × J`,
`RC` holds for the unbarred fields with centre `(f × g)(Γb)` iff it holds for the barred fields
with centre `Γb`. -/
theorem hasRegularCentreOn_reparam_iff {k : ℕ} {Λ : ℝ}
    (R : IsNullReparam (k + 1) f fi g gi I I' J J' Db D)
    (hr : ∀ q ∈ Db, r (f q.1, g q.2) = rb q) (hφ : ∀ q ∈ Db, φ (f q.1, g q.2) = φb q)
    (hΩ : ∀ q ∈ Db, Ω2 (f q.1, g q.2) = Ω2b q / (derivWithin f I q.1 * derivWithin g J q.2))
    (hsol : IsDoubleNullSolution k Λ Db Ω2b rb φb) {Γb : Set (ℝ × ℝ)} (hΓ : Γb ⊆ I ×ˢ J) :
    HasRegularCentreOn Λ D ((fun q => (f q.1, g q.2)) '' Γb) Ω2 r ↔
      HasRegularCentreOn Λ Db Γb Ω2b rb := by
  have hmass := fun {q} (hq : q ∈ Db) => (hawkingMass_sign_reparam R hr hφ hΩ hsol hq).1
  have hmemΓ : ∀ q ∈ Db, ((f q.1, g q.2) ∈ (fun q => (f q.1, g q.2)) '' Γb ↔ q ∈ Γb) := by
    intro q hq
    constructor
    · rintro ⟨γ, hγ, he⟩
      rwa [← R.injOn (hΓ hγ) (R.sub hq) he]
    · intro h; exact ⟨q, h, rfl⟩
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩
    · rw [← hr q hq.1]
      exact h1 _ ⟨(R.mem_image hq.1).1, (hmemΓ q hq.1).2 hq.2⟩
    · rw [← hr q hq.1]
      exact h2 _ ⟨(R.mem_image hq.1).1, fun h => hq.2 ((hmemΓ q hq.1).1 h)⟩
    · rw [← hmass hq.1]
      exact h3 _ ⟨(R.mem_image hq.1).1, (hmemΓ q hq.1).2 hq.2⟩
  · rintro ⟨h1, h2, h3⟩
    have hD : ∀ p ∈ D, ∃ q ∈ Db, (f q.1, g q.2) = p := by
      intro p hp; rw [R.image] at hp; exact hp
    refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
    · obtain ⟨q, hq, rfl⟩ := hD p hp.1
      rw [hr q hq]; exact h1 q ⟨hq, (hmemΓ q hq).1 hp.2⟩
    · obtain ⟨q, hq, rfl⟩ := hD p hp.1
      rw [hr q hq]; exact h2 q ⟨hq, fun h => hp.2 ((hmemΓ q hq).2 h)⟩
    · obtain ⟨q, hq, rfl⟩ := hD p hp.1
      rw [hmass hq]; exact h3 q ⟨hq, (hmemΓ q hq).1 hp.2⟩

/-- GT-32, the diagonal clause (rev. 3, G32-1): `f × g` maps the diagonal `Γ = {u = v}` (within
`I × J`) into the diagonal iff `f = g` on `I ∩ J`. -/
theorem image_centerLine_subset_iff :
    ((fun q : ℝ × ℝ => (f q.1, g q.2)) '' (centerLine ∩ I ×ˢ J) ⊆ centerLine) ↔
      ∀ x ∈ I ∩ J, f x = g x := by
  constructor
  · intro h x hx
    exact h ⟨(x, x), ⟨rfl, hx.1, hx.2⟩, rfl⟩
  · rintro h _ ⟨q, ⟨hq, hI, hJ⟩, rfl⟩
    have hq' : q.1 = q.2 := hq
    show f q.1 = g q.2
    rw [← hq']
    exact h q.1 ⟨hI, hq' ▸ hJ⟩

/-- Graph node GT-32: covariance under null
reparametrisation. Let `f : I → I'`, `g : J → J'` be increasing `C^{k+1}` diffeomorphisms of
intervals (inverses `fi`, `gi`), `Db ⊆ I × J`, `D = (f × g)(Db)`, and define the unbarred fields by
`r(f ū, g v̄) = r̄(ū, v̄)`, `φ(f ū, g v̄) = φ̄(ū, v̄)`, `Ω²(f ū, g v̄) = Ω̄²(ū, v̄)/(f'(ū) g'(v̄))`.
Then: `(Ω², r, φ)` is a `C^k` solution on `D` iff `(Ω̄², r̄, φ̄)` is one on `Db`; the class `C^k`
is preserved in both directions; for a solution, `m` and the sign of `∂_v r` are preserved; the
past-set structure is preserved; `RC` is preserved with `Γ` replaced by `(f × g)(Γ)`; and the
diagonal is mapped into the diagonal iff `f = g` (on `I ∩ J`). -/
theorem gt32_nullReparamCovariance {k : ℕ} {Λ : ℝ}
    (hf : IsIncrDiffeoOn (k + 1) f fi I I') (hg : IsIncrDiffeoOn (k + 1) g gi J J')
    (hDb : Db ⊆ I ×ˢ J) (hD : D = (fun q => (f q.1, g q.2)) '' Db)
    (hr : ∀ q ∈ Db, r (f q.1, g q.2) = rb q) (hφ : ∀ q ∈ Db, φ (f q.1, g q.2) = φb q)
    (hΩ : ∀ q ∈ Db, Ω2 (f q.1, g q.2) = Ω2b q / (derivWithin f I q.1 * derivWithin g J q.2)) :
    (IsDoubleNullSolution k Λ D Ω2 r φ ↔ IsDoubleNullSolution k Λ Db Ω2b rb φb) ∧
    ((ContDiffOn ℝ k Ω2 D ∧ ContDiffOn ℝ (k + 1 : ℕ) r D ∧ ContDiffOn ℝ k φ D) ↔
      (ContDiffOn ℝ k Ω2b Db ∧ ContDiffOn ℝ (k + 1 : ℕ) rb Db ∧ ContDiffOn ℝ k φb Db)) ∧
    (IsDoubleNullSolution k Λ Db Ω2b rb φb → ∀ q ∈ Db,
      hawkingMass Λ D Ω2 r (f q.1, g q.2) = hawkingMass Λ Db Ω2b rb q ∧
      SignType.sign (partialV D r (f q.1, g q.2)) = SignType.sign (partialV Db rb q)) ∧
    (∀ S ⊆ I ×ˢ J, IsPastSetIn D ((fun q => (f q.1, g q.2)) '' S) ↔ IsPastSetIn Db S) ∧
    (IsDoubleNullSolution k Λ Db Ω2b rb φb → ∀ Γb ⊆ I ×ˢ J,
      HasRegularCentreOn Λ D ((fun q => (f q.1, g q.2)) '' Γb) Ω2 r ↔
        HasRegularCentreOn Λ Db Γb Ω2b rb) ∧
    (((fun q : ℝ × ℝ => (f q.1, g q.2)) '' (centerLine ∩ I ×ˢ J) ⊆ centerLine) ↔
      ∀ x ∈ I ∩ J, f x = g x) := by
  have R : IsNullReparam (k + 1) f fi g gi I I' J J' Db D := ⟨hf, hg, hDb, hD⟩
  exact ⟨isDoubleNullSolution_reparam_iff R hr hφ hΩ, contDiff_reparam_iff R hr hφ hΩ,
    fun hsol q hq => hawkingMass_sign_reparam R hr hφ hΩ hsol hq,
    fun S hS => isPastSetIn_reparam_iff R hS,
    fun hsol Γb hΓ => hasRegularCentreOn_reparam_iff R hr hφ hΩ hsol hΓ,
    image_centerLine_subset_iff⟩

end DoubleNull
end CriticalCollapse
