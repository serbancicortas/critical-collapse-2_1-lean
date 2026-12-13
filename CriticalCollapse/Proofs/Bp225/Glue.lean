module

public import CriticalCollapse.Proofs.CextO.Locality
public import CriticalCollapse.Proofs.CentreExt.RhoTCoordinates
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Model.IsMaximalDevelopment

@[expose] public section
namespace CriticalCollapse.Bp225
open Set Filter Topology

/-- Locality of within-domain `C^n` regularity for a two-piece union `S = E ∪ W` of relatively
open subsets of `T` (the same argument as the union step of graph node GT-21). -/
theorem contDiffOn_two_pieces {n : WithTop ℕ∞} {E W : Set (ℝ × ℝ)} {T : Set (ℝ × ℝ)}
    {UE UW : Set (ℝ × ℝ)} (hUE : IsOpen UE) (hUW : IsOpen UW)
    (hE : E = UE ∩ T) (hW : W = UW ∩ T) {f fE fW : ℝ × ℝ → ℝ}
    (hcE : ContDiffOn ℝ n fE E) (hcW : ContDiffOn ℝ n fW W)
    (heE : EqOn f fE E) (heW : EqOn f fW W) : ContDiffOn ℝ n f (E ∪ W) := by
  have hgerm : ∀ {A : Set (ℝ × ℝ)} {UA : Set (ℝ × ℝ)}, IsOpen UA → A = UA ∩ T →
      A ⊆ E ∪ W → E ∪ W ⊆ T → ∀ {p}, p ∈ A → A =ᶠ[𝓝 p] (E ∪ W) := by
    intro A UA hUA hA hsub hT p hp
    apply CextO.set_germ_of_mem_nhdsWithin hsub
    refine mem_nhdsWithin.mpr ⟨UA, hUA, (hA ▸ hp : p ∈ UA ∩ T).1, fun q hq => ?_⟩
    rw [hA]; exact ⟨hq.1, hT hq.2⟩
  have hT : E ∪ W ⊆ T := union_subset (hE ▸ inter_subset_right) (hW ▸ inter_subset_right)
  rintro p (hp | hp)
  · exact ((hcE p hp).congr_of_mem heE hp).congr_set
      (hgerm hUE hE subset_union_left hT hp)
  · exact ((hcW p hp).congr_of_mem heW hp).congr_set
      (hgerm hUW hW subset_union_right hT hp)

/-- Gluing of an extension: if `E` is a `C^k` development of `ψd` and `W ⊆ T` is a relatively
open past set carrying a `C^k` double-null solution with regular centre whose fields agree with
those of `E` on `E ∩ W`, then `E ∪ W` is a `C^k` development of `ψd` extending `E` (fields equal
to those of `E` on `E`, and to those of `W` on `W`). This is the 'carrying D's fields on the
second piece' step of the proof of BP-DOD', and the same locality
argument as the union step of GT-21. -/
theorem isDevelopment_glue {k : ℕ} {Λ rIn : ℝ} {ψd : ℝ → ℝ} {E W : Set (ℝ × ℝ)}
    {ΩE rE φE ΩW rW φW : ℝ × ℝ → ℝ}
    (hE : IsDevelopment k Λ rIn ψd E ΩE rE φE)
    (hWopen : ∃ U : Set (ℝ × ℝ), IsOpen U ∧ W = U ∩ domainOfDependence rIn)
    (hWpast : ∀ p ∈ W, ∀ q ∈ domainOfDependence rIn, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ W)
    (hWsol : IsDoubleNullSolution k Λ W ΩW rW φW)
    (hWreg : ∀ p ∈ W, 0 ≤ rW p ∧ (rW p = 0 ↔ p ∈ centerLine))
    (hWmass : ∀ p ∈ W, p ∈ centerLine → hawkingMass Λ W ΩW rW p = 0)
    (hagree : ∀ p ∈ E ∩ W, ΩE p = ΩW p ∧ rE p = rW p ∧ φE p = φW p) :
    ∃ Ω' r' φ' : ℝ × ℝ → ℝ,
      IsDevelopment k Λ rIn ψd (E ∪ W) Ω' r' φ' ∧
      EqOn Ω' ΩE E ∧ EqOn r' rE E ∧ EqOn φ' φE E ∧
      EqOn Ω' ΩW W ∧ EqOn r' rW W ∧ EqOn φ' φW W := by
  classical
  obtain ⟨h0, hEsub, ⟨UE, hUE, hEUE⟩, hEpast, hEcone, hEsol, hEreg, hEmass, hEinit⟩ := hE
  obtain ⟨UW, hUW, hWUW⟩ := hWopen
  have hWsub : W ⊆ domainOfDependence rIn := hWUW ▸ inter_subset_right
  let Ω' : ℝ × ℝ → ℝ := fun p => if p ∈ E then ΩE p else ΩW p
  let r' : ℝ × ℝ → ℝ := fun p => if p ∈ E then rE p else rW p
  let φ' : ℝ × ℝ → ℝ := fun p => if p ∈ E then φE p else φW p
  have hΩE : EqOn Ω' ΩE E := fun p hp => by simp [Ω', hp]
  have hrE : EqOn r' rE E := fun p hp => by simp [r', hp]
  have hφE : EqOn φ' φE E := fun p hp => by simp [φ', hp]
  have hΩW : EqOn Ω' ΩW W := fun p hp => by
    by_cases h : p ∈ E
    · simp only [Ω', h, ↓reduceIte]; exact (hagree p ⟨h, hp⟩).1
    · simp [Ω', h]
  have hrW : EqOn r' rW W := fun p hp => by
    by_cases h : p ∈ E
    · simp only [r', h, ↓reduceIte]; exact (hagree p ⟨h, hp⟩).2.1
    · simp [r', h]
  have hφW : EqOn φ' φW W := fun p hp => by
    by_cases h : p ∈ E
    · simp only [φ', h, ↓reduceIte]; exact (hagree p ⟨h, hp⟩).2.2
    · simp [φ', h]
  refine ⟨Ω', r', φ', ?_, hΩE, hrE, hφE, hΩW, hrW, hφW⟩
  have hSsub : E ∪ W ⊆ domainOfDependence rIn := union_subset hEsub hWsub
  have hS : E ∪ W = (UE ∪ UW) ∩ domainOfDependence rIn := by
    rw [hEUE, hWUW, union_inter_distrib_right]
  -- domain germs
  have hgermE : ∀ {p}, p ∈ E → E =ᶠ[𝓝 p] (E ∪ W) := by
    intro p hp
    apply CextO.set_germ_of_mem_nhdsWithin subset_union_left
    refine mem_nhdsWithin.mpr ⟨UE, hUE, (hEUE ▸ hp : p ∈ UE ∩ _).1, fun q hq => ?_⟩
    rw [hEUE]; exact ⟨hq.1, hSsub hq.2⟩
  have hgermW : ∀ {p}, p ∈ W → W =ᶠ[𝓝 p] (E ∪ W) := by
    intro p hp
    apply CextO.set_germ_of_mem_nhdsWithin subset_union_right
    refine mem_nhdsWithin.mpr ⟨UW, hUW, (hWUW ▸ hp : p ∈ UW ∩ _).1, fun q hq => ?_⟩
    rw [hWUW]; exact ⟨hq.1, hSsub hq.2⟩
  have hEsys := Model2.pDoubleNullSystem_iff.mp hEsol
  have hWsys := Model2.pDoubleNullSystem_iff.mp hWsol
  have evE : ∀ {f g : ℝ × ℝ → ℝ}, EqOn g f E → ∀ {p : ℝ × ℝ}, f =ᶠ[𝓝[E] p] g :=
    fun h => Filter.eventually_of_mem self_mem_nhdsWithin (fun q hq => (h hq).symm)
  have evW : ∀ {f g : ℝ × ℝ → ℝ}, EqOn g f W → ∀ {p : ℝ × ℝ}, f =ᶠ[𝓝[W] p] g :=
    fun h => Filter.eventually_of_mem self_mem_nhdsWithin (fun q hq => (h hq).symm)
  have hsolS : IsDoubleNullSolution k Λ (E ∪ W) Ω' r' φ' := by
    refine Model2.pDoubleNullSystem_iff.mpr ⟨hEsys.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hS, inter_comm]
      exact (CentreExt.uniqueDiffOn_centreTriangle (show (0:ℝ) < 2 * rIn by linarith)).inter
        (hUE.union hUW)
    · exact contDiffOn_two_pieces hUE hUW hEUE hWUW hEsys.2.2.1 hWsys.2.2.1 hΩE hΩW
    · exact contDiffOn_two_pieces hUE hUW hEUE hWUW hEsys.2.2.2.1 hWsys.2.2.2.1 hrE hrW
    · exact contDiffOn_two_pieces hUE hUW hEUE hWUW hEsys.2.2.2.2.1 hWsys.2.2.2.2.1 hφE hφW
    · rintro p (hp | hp)
      · rw [hΩE hp]; exact hEsys.2.2.2.2.2.1 p hp
      · rw [hΩW hp]; exact hWsys.2.2.2.2.2.1 p hp
    · rintro p (hp | hp)
      · exact CextO.doubleNullSystemAt_germ (hgermE hp) (evE hΩE) (evE hrE) (evE hφE)
          (hΩE hp).symm (hrE hp).symm (hφE hp).symm (hEsys.2.2.2.2.2.2 p hp)
      · exact CextO.doubleNullSystemAt_germ (hgermW hp) (evW hΩW) (evW hrW) (evW hφW)
          (hΩW hp).symm (hrW hp).symm (hφW hp).symm (hWsys.2.2.2.2.2.2 p hp)
  refine ⟨h0, hSsub, ⟨UE ∪ UW, hUE.union hUW, hS⟩, ?_, ?_, hsolS, ?_, ?_, ?_⟩
  · rintro p (hp | hp) q hq hu hv
    · exact Or.inl (hEpast p hp q hq hu hv)
    · exact Or.inr (hWpast p hp q hq hu hv)
  · exact fun p hp => Or.inl (hEcone hp)
  · rintro p (hp | hp)
    · rw [hrE hp]; exact hEreg p hp
    · rw [hrW hp]; exact hWreg p hp
  · rintro p (hp | hp) hc
    · rw [← CextO.hawkingMass_germ_eq (hgermE hp) (hΩE hp).symm (evE hrE) (hrE hp).symm]
      exact hEmass p hp hc
    · rw [← CextO.hawkingMass_germ_eq (hgermW hp) (hΩW hp).symm (evW hrW) (hrW hp).symm]
      exact hWmass p hp hc
  · intro p hp
    have hpE := hEcone hp
    rw [hrE hpE, hφE hpE]; exact hEinit p hp

/-- Extension of `E` by a `v`-strip of another development: if `D` is a `C^k` development (of any
data) and the fields of `D` and `E` agree on `E ∩ D ∩ {v < t}`, then `E ∪ (D ∩ {v < t})` is a
`C^k` development of `E`'s data extending `E`, with the fields of `D` on the strip. This is the
case `y = (s,s)` of the proof of BP-DOD', where the data match
because `v < t ≤ 2ρ`. -/
theorem isDevelopment_extend_strip {k : ℕ} {Λ rIn : ℝ} {ψd φd : ℝ → ℝ} {E D : Set (ℝ × ℝ)}
    {ΩE rE φE ΩD rD φD : ℝ × ℝ → ℝ}
    (hE : IsDevelopment k Λ rIn ψd E ΩE rE φE)
    (hD : IsDevelopment k Λ rIn φd D ΩD rD φD) (t : ℝ)
    (hagree : ∀ p ∈ E ∩ D, p.2 < t → ΩE p = ΩD p ∧ rE p = rD p ∧ φE p = φD p) :
    ∃ Ω' r' φ' : ℝ × ℝ → ℝ,
      IsDevelopment k Λ rIn ψd (E ∪ (D ∩ {p | p.2 < t})) Ω' r' φ' ∧
      EqOn Ω' ΩE E ∧ EqOn r' rE E ∧ EqOn φ' φE E ∧
      EqOn Ω' ΩD (D ∩ {p | p.2 < t}) ∧ EqOn r' rD (D ∩ {p | p.2 < t}) ∧
      EqOn φ' φD (D ∩ {p | p.2 < t}) := by
  obtain ⟨h0, hDsub, ⟨U, hU, hDU⟩, hDpast, hDcone, hDsol, hDreg, hDmass, hDinit⟩ := hD
  have hV : IsOpen {p : ℝ × ℝ | p.2 < t} := isOpen_lt continuous_snd continuous_const
  have hWU : D ∩ {p : ℝ × ℝ | p.2 < t} = (U ∩ {p | p.2 < t}) ∩ domainOfDependence rIn := by
    rw [hDU]; ext p; simp only [mem_inter_iff, mem_ofPred_eq]; tauto
  have hWD : D ∩ {p : ℝ × ℝ | p.2 < t} ⊆ D := inter_subset_left
  have hgerm : ∀ {p : ℝ × ℝ}, p ∈ D ∩ {p : ℝ × ℝ | p.2 < t} →
      D =ᶠ[𝓝 p] (D ∩ {p : ℝ × ℝ | p.2 < t}) := by
    intro p hp
    refine (CextO.set_germ_of_mem_nhdsWithin hWD ?_).symm
    exact mem_nhdsWithin.mpr ⟨{p | p.2 < t}, hV, hp.2, fun q hq => ⟨hq.2, hq.1⟩⟩
  have hQ : UniqueDiffOn ℝ (D ∩ {p : ℝ × ℝ | p.2 < t}) := by
    rw [hWU, inter_comm]
    exact (CentreExt.uniqueDiffOn_centreTriangle (show (0:ℝ) < 2 * rIn by linarith)).inter
      (hU.inter hV)
  refine isDevelopment_glue hE ⟨U ∩ {p | p.2 < t}, hU.inter hV, hWU⟩ ?_
    (Model2.isDoubleNullSolution_mono hDsol hWD hQ) ?_ ?_ ?_
  · intro p hp q hq hu hv
    exact ⟨hDpast p hp.1 q hq hu hv, lt_of_le_of_lt hv hp.2⟩
  · exact fun p hp => hDreg p hp.1
  · intro p hp hc
    rw [← CextO.hawkingMass_germ_eq (hgerm hp) rfl
      (Filter.EventuallyEq.refl _ _) rfl]
    exact hDmass p hp.1 hc
  · exact fun p hp => hagree p ⟨hp.1, hp.2.1⟩ hp.2.2

end CriticalCollapse.Bp225
