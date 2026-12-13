module

public import CriticalCollapse.Proofs.RiEps.BondiC3Regularity

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-BCU (RIEOPEN-CLOSE §3.9 §4): every iterated genuine Bondi null derivative
through order three pulls back to the iterated frozen partialU. The
variable null coefficient is differentiated on every iteration. The
inverse chart, transported-field regularity and null identities are
constructed from finite source regularity. -/
theorem bondi_iterateN_on_compactImage
    {D : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hcompact : IsCompact D)
    (hsections : ∀ u : ℝ, ({v : ℝ | (u,v) ∈ D}).OrdConnected)
    (hr : ContDiffOn ℝ 4 r D) (hf : ContDiffOn ℝ 3 f D)
    (hP : ∀ p ∈ D, 0 < partialV D r p) :
    let chart := Gt36.bondiMap r
    let B := chart '' D
    let inv := Function.invFunOn chart D
    let F := fun q => f (inv q)
    let bar := fun q => -2*partialU D r (inv q)
    let N := fun g q => BondiConv2.bondiN B (bar q) g q
    ∀ j : ℕ, j ≤ 3 →
      ContDiffOn ℝ (3-j : ℕ) (N^[j] F) B ∧
      EqOn (fun p => (N^[j] F) (chart p)) ((partialU D)^[j] f) D := by
  intro chart B inv F bar N
  have hc := Gt36.gt36_compact_chart hD hcompact hsections hr hP
  have hB := bondiImage_uniqueDiffOn hD (hr.differentiableOn (by norm_num))
    (fun p hp => (hP p hp).ne')
  have hmap : MapsTo inv B D := (surjOn_image chart D).mapsTo_invFunOn
  have hi : ContDiffOn ℝ 3 inv B := hc.2.2.2.2.of_le (by norm_num)
  have hF : ContDiffOn ℝ 3 F B := hf.comp hi hmap
  have hbar : ContDiffOn ℝ 3 bar B :=
    (contDiffOn_const.mul (contDiffOn_partialU (n := 3) hr hD)).comp hi hmap
  have hreg (j k : ℕ) (hjk : k+j ≤ 3) : ContDiffOn ℝ k (N^[j] F) B :=
    contDiffOn_iterate_bondiN hB j k
      (hbar.of_le (by exact_mod_cast hjk)) (hF.of_le (by exact_mod_cast hjk))
  have hEq (j : ℕ) : j ≤ 3 →
      EqOn (fun p => (N^[j] F) (chart p)) ((partialU D)^[j] f) D := by
    induction j with
    | zero =>
      intro _ p hp
      exact congrArg f (hc.1.injOn.leftInvOn_invFunOn hp)
    | succ j ih =>
      intro hj p hp
      have hj3 : j ≤ 3 := by omega
      have hE := ih hj3
      have hNj := hreg j 1 (by omega)
      have H := (Gt36.gt36_conversion_identities hD hp
        (hr.differentiableOn (by norm_num) p hp)
        (hNj.differentiableOn (by norm_num) _ (mem_image_of_mem chart hp))
        (hP p hp).ne').2
      rw [partialU_congr hE hp] at H
      have hval : bar (chart p) = -2*partialU D r p :=
        congrArg (fun p => -2*partialU D r p) (hc.1.injOn.leftInvOn_invFunOn hp)
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      change BondiConv2.bondiN B (bar (chart p)) (N^[j] F) (chart p) = _
      rw [hval]
      exact H
  intro j hj
  exact ⟨hreg j (3-j) (by omega),hEq j hj⟩

/-- Graph node RIE-BCU (RIEOPEN-CLOSE §3.9): the remaining
radial/second-null derivative is the actual inverse-chart derivative,
with its exact radius denominator. Together with pure null orders two
and three this transfers the higher-u HU rows to the Bondi frame. -/
theorem bondi_secondN_firstRadial_on_compactImage
    {D : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hcompact : IsCompact D)
    (hsections : ∀ u : ℝ, ({v : ℝ | (u,v) ∈ D}).OrdConnected)
    (hr : ContDiffOn ℝ 4 r D) (hf : ContDiffOn ℝ 3 f D)
    (hP : ∀ p ∈ D, 0 < partialV D r p) :
    let chart := Gt36.bondiMap r
    let B := chart '' D
    let inv := Function.invFunOn chart D
    let F := fun q => f (inv q)
    let bar := fun q => -2*partialU D r (inv q)
    let N := fun g q => BondiConv2.bondiN B (bar q) g q
    ∀ p ∈ D,
      (N^[2] F) (chart p) = partialU D (partialU D f) p ∧
      (N^[3] F) (chart p) = partialU D (partialU D (partialU D f)) p ∧
      partialV B (N^[2] F) (chart p) =
        partialV D (partialU D (partialU D f)) p/partialV D r p := by
  intro chart B inv F bar N p hp
  have H := bondi_iterateN_on_compactImage hD hcompact hsections hr hf hP
  have hreg : ContDiffOn ℝ 1 (N^[2] F) B := (H 2 (by norm_num)).1
  have hEq := (H 2 (by norm_num)).2
  have he := (Gt36.gt36_conversion_identities hD hp
    (hr.differentiableOn (by norm_num) p hp)
    (hreg.differentiableOn (by norm_num) _ (mem_image_of_mem chart hp))
    (hP p hp).ne').1
  rw [partialV_congr hEq hp] at he
  exact ⟨hEq hp,(H 3 le_rfl).2 hp,he⟩

end CriticalCollapse.RiEps
