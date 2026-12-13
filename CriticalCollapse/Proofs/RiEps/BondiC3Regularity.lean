module

public import CriticalCollapse.Proofs.RiEps.BondiCompactCubic

@[expose] public section
namespace CriticalCollapse.RiEps
open Set

/-- Graph node RIE-BCU ( §4): finite regularity
of iterated null derivatives, with the variable gammabar coefficient.
The coefficient is differentiated at every iteration. -/
theorem contDiffOn_iterate_bondiN {B : Set (ℝ × ℝ)} {bar : ℝ × ℝ → ℝ}
    (hB : UniqueDiffOn ℝ B) (j : ℕ) :
    ∀ (k : ℕ) {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ (k+j : ℕ) bar B →
      ContDiffOn ℝ (k+j : ℕ) f B →
      ContDiffOn ℝ k ((fun g q => BondiConv2.bondiN B (bar q) g q)^[j] f) B := by
  induction j with
  | zero => intro k f _ hf; simpa using hf
  | succ j ih =>
    intro k f hb hf
    rw [Function.iterate_succ_apply]
    apply ih k (hb.of_le (by exact_mod_cast (by omega : k+j ≤ k+(j+1))))
    have hf' : ContDiffOn ℝ ((k+j)+1 : ℕ) f B := by simpa [Nat.add_assoc] using hf
    have hb' : ContDiffOn ℝ (k+j : ℕ) bar B :=
      hb.of_le (by exact_mod_cast (by omega : k+j ≤ k+(j+1)))
    exact (Calc.contDiffOn_partialU hB hf').sub
      ((contDiffOn_const.mul hb').mul (Calc.contDiffOn_partialV hB hf'))

/-- Graph node RIE-BCU ( §4): finite regularity
of repeated coordinate-u derivatives on the retained Bondi domain. -/
theorem contDiffOn_iterate_partialU {B : Set (ℝ × ℝ)} (hB : UniqueDiffOn ℝ B) (j : ℕ) :
    ∀ (k : ℕ) {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ (k+j : ℕ) f B →
      ContDiffOn ℝ k ((partialU B)^[j] f) B := by
  induction j with
  | zero => intro k f hf; simpa using hf
  | succ j ih =>
    intro k f hf
    rw [Function.iterate_succ_apply]
    exact ih k (Calc.contDiffOn_partialU hB
      (n := k+j) (by simpa [Nat.add_assoc] using hf))

/-- Graph node RIE-BCU ( §4): every ordered
frame and coordinate derivative through total order three is continuous
on the genuine domain. Pointwise estimates alone are not used to infer
classical C3 regularity. -/
theorem bondiOrderedJets_continuous {B : Set (ℝ × ℝ)} {bar f : ℝ × ℝ → ℝ}
    (hB : UniqueDiffOn ℝ B) (hbar : ContDiffOn ℝ 3 bar B) (hf : ContDiffOn ℝ 3 f B)
    (a b : ℕ) (hab : a+b ≤ 3) :
    ContinuousOn ((partialV B)^[a]
      ((fun g q => BondiConv2.bondiN B (bar q) g q)^[b] f)) B ∧
    ContinuousOn ((partialV B)^[a] ((partialU B)^[b] f)) B := by
  have hf' : ContDiffOn ℝ (a+b : ℕ) f B := hf.of_le (by exact_mod_cast hab)
  have hb' : ContDiffOn ℝ (a+b : ℕ) bar B := hbar.of_le (by exact_mod_cast hab)
  have hn := contDiffOn_iterate_bondiN hB b a hb' hf'
  have hu := contDiffOn_iterate_partialU hB b a hf' 
  exact ⟨(Calc.contDiffOn_iterate_partialV hB a 0 (by simpa using hn)).continuousOn,
    (Calc.contDiffOn_iterate_partialV hB a 0 (by simpa using hu)).continuousOn⟩

/-- Graph node RIE-BCU ( §4): the primitive
classical C3 solution gives a genuine C3 Bondi triple on its compact
image, and continuous ordered frame/coordinate jets of every required
order. This qualitative component retains the complete image and does
not assert an epsilon-uniform numerical bound. -/
theorem bondiC3_orderedRegularity_of_solution {D : Set (ℝ × ℝ)} {Lambda : ℝ}
    {O r phi : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 3 Lambda D O r phi)
    (hcompact : IsCompact D)
    (hsections : ∀ u : ℝ, ({v : ℝ | (u,v) ∈ D}).OrdConnected)
    (hv : ∀ p ∈ D, 0 < partialV D r p) :
    let chart := Gt36.bondiMap r
    let B := chart '' D
    let inv := Function.invFunOn chart D
    let g := fun q => O q/partialV D r q
    let gb := fun q => -2*partialU D r q
    let phiB := fun q => phi (inv q)
    let gB := fun q => g (inv q)
    let gbB := fun q => gb (inv q)
    BijOn chart D B ∧ UniqueDiffOn ℝ B ∧
    ContDiffOn ℝ 3 phiB B ∧ ContDiffOn ℝ 3 gB B ∧ ContDiffOn ℝ 3 gbB B ∧
    ∀ f ∈ ({phiB,gB,gbB} : Set (ℝ × ℝ → ℝ)), ∀ a b : ℕ, a+b ≤ 3 →
      ContinuousOn ((partialV B)^[a]
        ((fun h q => BondiConv2.bondiN B (gbB q) h q)^[b] f)) B ∧
      ContinuousOn ((partialV B)^[a] ((partialU B)^[b] f)) B := by
  intro chart B inv g gb phiB gB gbB
  have hc := Gt36.gt36_compact_chart hs.2.1 hcompact hsections hs.2.2.2.1 hv
  have hB := bondiImage_uniqueDiffOn hs.2.1
    (hs.2.2.2.1.differentiableOn (by norm_num)) (fun p hp => (hv p hp).ne')
  have hf := Gt36.gt36_forward_regularity hs hv
  have hmap : MapsTo inv B D := (surjOn_image chart D).mapsTo_invFunOn
  have hi : ContDiffOn ℝ 3 inv B := hc.2.2.2.2.of_le (by norm_num)
  have hphi : ContDiffOn ℝ 3 phiB B := hs.2.2.2.2.1.comp hi hmap
  have hg : ContDiffOn ℝ 3 gB B := hf.2.1.comp hi hmap
  have hb : ContDiffOn ℝ 3 gbB B := hf.2.2.1.comp hi hmap
  refine ⟨hc.1,hB,hphi,hg,hb,?_⟩
  intro f hmem a b hab
  have hreg : ContDiffOn ℝ 3 f B := by
    simp only [mem_insert_iff,mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact hphi
    · exact hg
    · exact hb
  exact bondiOrderedJets_continuous hB hb hreg a b hab

end CriticalCollapse.RiEps
