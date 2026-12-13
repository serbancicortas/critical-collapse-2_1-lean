module

public import CriticalCollapse.Proofs.RiEps.BondiC3Regularity
public import CriticalCollapse.Proofs.DoubleNull.Calculus

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-BCU ( §4): the commutator
of the actual within-domain radial and null operators. Here b is half
of gammabar, so N=partialU-b partialV. Finite C2 and accumulation by
the interior justify commutation, including boundary points. -/
theorem bondiFrame_actual_commutator
    {B : Set (ℝ × ℝ)} {b f : ℝ × ℝ → ℝ}
    (hB : UniqueDiffOn ℝ B) (hclosure : B ⊆ closure (interior B))
    (hb : ContDiffOn ℝ 1 b B) (hf : ContDiffOn ℝ 2 f B)
    {p : ℝ × ℝ} (hp : p ∈ B) :
    let N := fun g q => partialU B g q-b q*partialV B g q
    N (partialV B f) p = partialV B (N f) p+
      partialV B b p*partialV B f p := by
  intro N
  have db := hb.differentiableOn (by norm_num) p hp
  have dfu := differentiableWithinAt_partialU hf hB hp
  have dfv := differentiableWithinAt_partialV hf hB hp
  have he : partialV B (N f) p =
      partialV B (partialU B f) p-
        (partialV B b p*partialV B f p+b p*partialV B (partialV B f) p) := by
    exact (partialV_sub (hB p hp) dfu (db.mul dfv)).trans
      (congrArg (fun x => partialV B (partialU B f) p-x)
        (partialV_mul (f := b) (g := partialV B f) (hB p hp) db dfv))
  change partialU B (partialV B f) p-b p*partialV B (partialV B f) p = _
  rw [partialU_partialV_comm hf hB hp (hclosure hp),he]
  ring

/-- Graph node RIE-BCU ( §4): first and second
radial derivatives of the actual coordinate-u conversion. All product
rules use the frozen within-domain derivatives. -/
theorem bondiFrame_actual_radial
    {B : Set (ℝ × ℝ)} {b f : ℝ × ℝ → ℝ}
    (hB : UniqueDiffOn ℝ B) (hb : ContDiffOn ℝ 2 b B)
    (hf : ContDiffOn ℝ 3 f B) {p : ℝ × ℝ} (hp : p ∈ B) :
    let N := fun g q => partialU B g q-b q*partialV B g q
    partialV B (partialU B f) p = partialV B (N f) p+
      partialV B b p*partialV B f p+b p*partialV B (partialV B f) p ∧
    partialV B (partialV B (partialU B f)) p =
      partialV B (partialV B (N f)) p+
      partialV B (partialV B b) p*partialV B f p+
      2*partialV B b p*partialV B (partialV B f) p+
      b p*partialV B (partialV B (partialV B f)) p := by
  intro N
  have hfu : ContDiffOn ℝ 2 (partialU B f) B := contDiffOn_partialU hf hB
  have hfv : ContDiffOn ℝ 2 (partialV B f) B := contDiffOn_partialV hf hB
  have hN : ContDiffOn ℝ 2 (N f) B := hfu.sub (hb.mul hfv)
  have heq : EqOn (partialU B f) (fun q => N f q+b q*partialV B f q) B :=
    fun q _ => by dsimp only [N]; ring
  have h1 (q : ℝ × ℝ) (hq : q ∈ B) :
      partialV B (partialU B f) q = partialV B (N f) q+
        partialV B b q*partialV B f q+b q*partialV B (partialV B f) q := by
    rw [partialV_congr heq hq,
      partialV_add (f := N f) (g := fun t => b t*partialV B f t) (hB q hq) (hN.differentiableOn (by norm_num) q hq)
        ((hb.differentiableOn (by norm_num) q hq).mul
          (hfv.differentiableOn (by norm_num) q hq)),
      partialV_mul (f := b) (g := partialV B f) (hB q hq) (hb.differentiableOn (by norm_num) q hq)
        (hfv.differentiableOn (by norm_num) q hq)]
    ring
  refine ⟨h1 p hp,?_⟩
  have db := hb.differentiableOn (by norm_num) p hp
  have dbv := differentiableWithinAt_partialV hb hB hp
  have dfv := hfv.differentiableOn (by norm_num) p hp
  have dfvv := differentiableWithinAt_partialV hfv hB hp
  have dN := differentiableWithinAt_partialV hN hB hp
  rw [partialV_congr h1 hp,
    partialV_add (f := fun t => partialV B (N f) t+partialV B b t*partialV B f t)
      (g := fun t => b t*partialV B (partialV B f) t) (hB p hp) (dN.add (dbv.mul dfv)) (db.mul dfvv),
    partialV_add (f := partialV B (N f)) (g := fun t => partialV B b t*partialV B f t) (hB p hp) dN (dbv.mul dfv),
    partialV_mul (f := partialV B b) (g := partialV B f) (hB p hp) dbv dfv,partialV_mul (f := b) (g := partialV B (partialV B f)) (hB p hp) db dfvv]
  ring

/-- Graph node RIE-BCU ( §4): the actual
second coordinate-u derivative, with its full variable coefficient.
The identity is derived from finite C2, rather than postulated as a
chart or frame conversion premise. -/
theorem bondiFrame_actual_second
    {B : Set (ℝ × ℝ)} {b f : ℝ × ℝ → ℝ}
    (hB : UniqueDiffOn ℝ B) (hclosure : B ⊆ closure (interior B))
    (hb : ContDiffOn ℝ 1 b B) (hf : ContDiffOn ℝ 2 f B)
    {p : ℝ × ℝ} (hp : p ∈ B) :
    let N := fun g q => partialU B g q-b q*partialV B g q
    let K := fun q => partialU B b q+b q*partialV B b q
    partialU B (partialU B f) p =
      N (N f) p+2*b p*partialV B (N f) p+
      (b p)^2*partialV B (partialV B f) p+K p*partialV B f p := by
  intro N K
  have hfu : ContDiffOn ℝ 1 (partialU B f) B := contDiffOn_partialU hf hB
  have hfv : ContDiffOn ℝ 1 (partialV B f) B := contDiffOn_partialV hf hB
  have hN : ContDiffOn ℝ 1 (N f) B := hfu.sub (hb.mul hfv)
  have heq : EqOn (partialU B f) (fun q => N f q+b q*partialV B f q) B :=
    fun q _ => by dsimp only [N]; ring
  rw [partialU_congr heq hp,
    partialU_add (f := N f) (g := fun t => b t*partialV B f t) (hB p hp) (hN.differentiableOn (by norm_num) p hp)
      ((hb.differentiableOn (by norm_num) p hp).mul
        (hfv.differentiableOn (by norm_num) p hp)),
    partialU_mul (f := b) (g := partialV B f) (hB p hp) (hb.differentiableOn (by norm_num) p hp)
      (hfv.differentiableOn (by norm_num) p hp)]
  have he := bondiFrame_actual_commutator hB hclosure hb hf hp
  dsimp only at he
  have he' : partialU B (partialV B f) p = partialV B (N f) p+
      partialV B b p*partialV B f p+b p*partialV B (partialV B f) p := by
    linarith only [he]
  rw [he']
  dsimp only [N,K]
  ring

end CriticalCollapse.RiEps
