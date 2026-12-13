module

public import CriticalCollapse.Proofs.RiEps.RadiusFourthSource

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.8, U9): the second
pure-u product rule with the frozen within-domain derivatives. -/
theorem partialU_secondProduct
    {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D) (hg : ContDiffOn ℝ 2 g D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (partialU D (fun q => f q*g q)) p =
      partialU D (partialU D f) p*g p+2*partialU D f p*partialU D g p+
      f p*partialU D (partialU D g) p := by
  have df := (hf.differentiableOn (by norm_num)) p hp
  have dg := (hg.differentiableOn (by norm_num)) p hp
  have dfu := differentiableWithinAt_partialU hf hD hp
  have dgu := differentiableWithinAt_partialU hg hD hp
  have he : EqOn (partialU D (fun q => f q*g q))
      (fun q => partialU D f q*g q+f q*partialU D g q) D :=
    fun q hq => partialU_mul (hD q hq)
      ((hf.differentiableOn (by norm_num)) q hq) ((hg.differentiableOn (by norm_num)) q hq)
  rw [partialU_congr he hp,partialU_add
    (f := fun q => partialU D f q*g q) (g := fun q => f q*partialU D g q)
    (hD p hp) (dfu.mul dg) (df.mul dgu),
    partialU_mul (f := partialU D f) (g := g) (hD p hp) dfu dg,
    partialU_mul (f := f) (g := partialU D g) (hD p hp) df dgu]
  ring

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.8, U9): the second
pure-u difference rule on the same closed carrier. -/
theorem partialU_secondSub
    {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D) (hg : ContDiffOn ℝ 2 g D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (partialU D (fun q => f q-g q)) p =
      partialU D (partialU D f) p-partialU D (partialU D g) p := by
  have he : EqOn (partialU D (fun q => f q-g q))
      (fun q => partialU D f q-partialU D g q) D :=
    fun q hq => partialU_sub (hD q hq)
      ((hf.differentiableOn (by norm_num)) q hq) ((hg.differentiableOn (by norm_num)) q hq)
  rw [partialU_congr he hp,partialU_sub (hD p hp)
    (differentiableWithinAt_partialU hf hD hp) (differentiableWithinAt_partialU hg hD hp)]

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.8, U9): twice
differentiating Ray-u gives the exact fourth-radius identity under
finite C4 radius and C3 scalar/lapse regularity. -/
theorem radiusFourthU_of_ray
    {D : Set (ℝ × ℝ)} {r phi L : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 4 r D)
    (hf : ContDiffOn ℝ 3 phi D) (hL : ContDiffOn ℝ 3 L D)
    (heq : EqOn (partialU D (partialU D r))
      (fun q => partialU D r q*partialU D L q-r q*(partialU D phi q)^2) D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (partialU D (partialU D (partialU D r))) p =
      partialU D (partialU D (partialU D r)) p*partialU D L p+
      2*partialU D (partialU D r) p*partialU D (partialU D L) p+
      partialU D r p*partialU D (partialU D (partialU D L)) p-
      partialU D (partialU D r) p*(partialU D phi p)^2-
      4*partialU D r p*partialU D phi p*partialU D (partialU D phi) p-
      2*r p*((partialU D (partialU D phi) p)^2+
        partialU D phi p*partialU D (partialU D (partialU D phi)) p) := by
  let a := partialU D phi
  have hr2 : ContDiffOn ℝ 2 r D := hr.of_le (by norm_num)
  have hp2 : ContDiffOn ℝ 2 (partialU D r) D :=
    (contDiffOn_partialU (n := 3) hr hD).of_le (by norm_num)
  have ha2 : ContDiffOn ℝ 2 a D := contDiffOn_partialU hf hD
  have hLu2 : ContDiffOn ℝ 2 (partialU D L) D := contDiffOn_partialU hL hD
  have heU : EqOn (partialU D (partialU D (partialU D r)))
      (partialU D (fun q => partialU D r q*partialU D L q-r q*(a q)^2)) D :=
    fun q hq => partialU_congr heq hq
  have hsq : partialU D (partialU D (fun q => (a q)^2)) p =
      2*(partialU D a p)^2+2*a p*partialU D (partialU D a) p := by
    have H := partialU_secondProduct hD ha2 ha2 hp
    simpa only [pow_two] using H.trans (by ring)
  rw [partialU_congr heU hp,
    partialU_secondSub hD (hp2.mul hLu2) (hr2.mul (ha2.pow 2)) hp,
    partialU_secondProduct hD hp2 hLu2 hp,
    partialU_secondProduct hD hr2 (ha2.pow 2) hp,
    partialU_sq (hD p hp) ((ha2.differentiableOn (by norm_num)) p hp),hsq]
  dsimp only [a]
  ring

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.8, U9): the actual
C3 solution obeys the fourth-u radius identity; its primitive Ray-u
equation is expanded inside the proof. -/
theorem radiusFourthU_of_solution
    {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ} {Lambda : ℝ}
    (hs : IsDoubleNullSolution 3 Lambda D O r phi)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    let L := fun q => Real.log (O q)
    partialU D (partialU D (partialU D (partialU D r))) p =
      partialU D (partialU D (partialU D r)) p*partialU D L p+
      2*partialU D (partialU D r) p*partialU D (partialU D L) p+
      partialU D r p*partialU D (partialU D (partialU D L)) p-
      partialU D (partialU D r) p*(partialU D phi p)^2-
      4*partialU D r p*partialU D phi p*partialU D (partialU D phi) p-
      2*r p*((partialU D (partialU D phi) p)^2+
        partialU D phi p*partialU D (partialU D (partialU D phi)) p) := by
  intro L
  have hlog : ContDiffOn ℝ 3 L D := hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  apply radiusFourthU_of_ray hs.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hlog _ hp
  intro q hq
  have H := (BPIds2.gt04_constraints_of_ray hs.2.1 (hs.2.2.2.1.of_le (by norm_num))
    (hs.2.2.1.of_le (by norm_num)) hq (hs.2.2.2.2.2.1 q hq)
    (hs.2.2.2.2.2.2 q hq).2.2.2.1 (hs.2.2.2.2.2.2 q hq).2.2.2.2).1
  dsimp only [GT03.constraintU] at H
  dsimp only [L]
  linarith only [H]

end CriticalCollapse.RiEps
