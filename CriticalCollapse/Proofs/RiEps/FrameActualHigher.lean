module

public import CriticalCollapse.Proofs.RiEps.FrameActualCalculus

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-BCU ( §4): the final mixed
coordinate derivative on the actual domain, retaining the derivative
of K=partialU b+b partialV b. -/
theorem bondiFrame_actual_second_radial
    {B : Set (ℝ × ℝ)} {b f : ℝ × ℝ → ℝ}
    (hB : UniqueDiffOn ℝ B) (hclosure : B ⊆ closure (interior B))
    (hb : ContDiffOn ℝ 2 b B) (hf : ContDiffOn ℝ 3 f B)
    {p : ℝ × ℝ} (hp : p ∈ B) :
    let N := fun g q => partialU B g q-b q*partialV B g q
    let K := fun q => partialU B b q+b q*partialV B b q
    partialV B (partialU B (partialU B f)) p =
      partialV B (N (N f)) p+2*partialV B b p*partialV B (N f) p+
      2*b p*partialV B (partialV B (N f)) p+
      2*b p*partialV B b p*partialV B (partialV B f) p+
      (b p)^2*partialV B (partialV B (partialV B f)) p+
      partialV B K p*partialV B f p+K p*partialV B (partialV B f) p := by
  intro N K
  have hbu : ContDiffOn ℝ 1 (partialU B b) B := contDiffOn_partialU hb hB
  have hbv : ContDiffOn ℝ 1 (partialV B b) B := contDiffOn_partialV hb hB
  have hb1 : ContDiffOn ℝ 1 b B := hb.of_le (by norm_num)
  have hfu : ContDiffOn ℝ 2 (partialU B f) B := contDiffOn_partialU hf hB
  have hfv : ContDiffOn ℝ 2 (partialV B f) B := contDiffOn_partialV hf hB
  have hN : ContDiffOn ℝ 2 (N f) B := hfu.sub (hb.mul hfv)
  have hNN : ContDiffOn ℝ 1 (N (N f)) B :=
    (contDiffOn_partialU (n := 1) hN hB).sub (hb1.mul (contDiffOn_partialV (n := 1) hN hB))
  have hK : ContDiffOn ℝ 1 K B := hbu.add (hb1.mul hbv)
  have db := hb.differentiableOn (by norm_num) p hp
  have dNN := hNN.differentiableOn (by norm_num) p hp
  have dDN := differentiableWithinAt_partialV hN hB hp
  have dD := hfv.differentiableOn (by norm_num) p hp
  have dDD := differentiableWithinAt_partialV hfv hB hp
  have dK := hK.differentiableOn (by norm_num) p hp
  have heq : EqOn (partialU B (partialU B f))
      (fun q => N (N f) q+2*b q*partialV B (N f) q+
        (b q)^2*partialV B (partialV B f) q+K q*partialV B f q) B := by
    intro q hq
    exact bondiFrame_actual_second hB hclosure hb1 (hf.of_le (by norm_num)) hq
  have hd := (((dNN.hasFDerivWithinAt.add
    ((db.hasFDerivWithinAt.const_mul 2).mul dDN.hasFDerivWithinAt)).add
      ((db.hasFDerivWithinAt.pow 2).mul dDD.hasFDerivWithinAt)).add
        (dK.hasFDerivWithinAt.mul dD.hasFDerivWithinAt))
  have H := partialV_eq_of_hasFDerivWithinAt hd (hB p hp)
  change partialV B (fun q => N (N f) q+2*b q*partialV B (N f) q+
    (b q)^2*partialV B (partialV B f) q+K q*partialV B f q) p = _ at H
  have hfold (g : ℝ × ℝ → ℝ) : fderivWithin ℝ g B p (0,1) = partialV B g p := rfl
  simp only [add_apply,smul_apply,smul_eq_mul,Nat.reduceSub,pow_one,nsmul_eq_mul,hfold] at H
  rw [partialV_congr heq hp,H]
  ring

/-- Graph node RIE-BCU ( §4): full cubic
coordinate conversion for frozen within-domain derivatives. The two
coefficient corrections K and J are differentiated functions; neither
is an assumed normal-ordering identity. -/
theorem bondiFrame_actual_third
    {B : Set (ℝ × ℝ)} {b f : ℝ × ℝ → ℝ}
    (hB : UniqueDiffOn ℝ B) (hclosure : B ⊆ closure (interior B))
    (hb : ContDiffOn ℝ 2 b B) (hf : ContDiffOn ℝ 3 f B)
    {p : ℝ × ℝ} (hp : p ∈ B) :
    let N := fun g q => partialU B g q-b q*partialV B g q
    let K := fun q => partialU B b q+b q*partialV B b q
    let J := fun q => partialU B K q+K q*partialV B b q+
      (b q)^2*partialV B (partialV B b) q
    partialU B (partialU B (partialU B f)) p =
      N (N (N f)) p+3*b p*partialV B (N (N f)) p+
      3*(b p)^2*partialV B (partialV B (N f)) p+
      (b p)^3*partialV B (partialV B (partialV B f)) p+
      3*K p*partialV B (N f) p+
      3*b p*K p*partialV B (partialV B f) p+J p*partialV B f p := by
  intro N K J
  have hb1 : ContDiffOn ℝ 1 b B := hb.of_le (by norm_num)
  have hbu : ContDiffOn ℝ 1 (partialU B b) B := contDiffOn_partialU hb hB
  have hbv : ContDiffOn ℝ 1 (partialV B b) B := contDiffOn_partialV hb hB
  have hfu : ContDiffOn ℝ 2 (partialU B f) B := contDiffOn_partialU hf hB
  have hfv : ContDiffOn ℝ 2 (partialV B f) B := contDiffOn_partialV hf hB
  have hN : ContDiffOn ℝ 2 (N f) B := hfu.sub (hb.mul hfv)
  have hNN : ContDiffOn ℝ 1 (N (N f)) B :=
    (contDiffOn_partialU (n := 1) hN hB).sub (hb1.mul (contDiffOn_partialV (n := 1) hN hB))
  have hK : ContDiffOn ℝ 1 K B := hbu.add (hb1.mul hbv)
  have db := hb.differentiableOn (by norm_num) p hp
  have dNN := hNN.differentiableOn (by norm_num) p hp
  have dDN := differentiableWithinAt_partialV hN hB hp
  have dD := hfv.differentiableOn (by norm_num) p hp
  have dDD := differentiableWithinAt_partialV hfv hB hp
  have dK := hK.differentiableOn (by norm_num) p hp
  have heq : EqOn (partialU B (partialU B f))
      (fun q => N (N f) q+2*b q*partialV B (N f) q+
        (b q)^2*partialV B (partialV B f) q+K q*partialV B f q) B := by
    intro q hq
    exact bondiFrame_actual_second hB hclosure hb1 (hf.of_le (by norm_num)) hq
  have hd := (((dNN.hasFDerivWithinAt.add
    ((db.hasFDerivWithinAt.const_mul 2).mul dDN.hasFDerivWithinAt)).add
      ((db.hasFDerivWithinAt.pow 2).mul dDD.hasFDerivWithinAt)).add
        (dK.hasFDerivWithinAt.mul dD.hasFDerivWithinAt))
  have H := partialU_eq_of_hasFDerivWithinAt hd (hB p hp)
  change partialU B (fun q => N (N f) q+2*b q*partialV B (N f) q+
    (b q)^2*partialV B (partialV B f) q+K q*partialV B f q) p = _ at H
  have hcommN := bondiFrame_actual_commutator hB hclosure hb1 hN hp
  have hcomm := bondiFrame_actual_commutator hB hclosure hb1 (hf.of_le (by norm_num)) hp
  have hcomm2 := Calc.iterate_partialV_partialU_comm hB hclosure 2 hf hp
  change partialV B (partialV B (partialU B f)) p =
    partialU B (partialV B (partialV B f)) p at hcomm2
  have hUDD := (bondiFrame_actual_radial hB hb hf hp).2
  rw [hcomm2] at hUDD
  have hfold (g : ℝ × ℝ → ℝ) : fderivWithin ℝ g B p (1,0) = partialU B g p := rfl
  simp only [add_apply,smul_apply,smul_eq_mul,Nat.reduceSub,pow_one,nsmul_eq_mul,hfold] at H
  rw [partialU_congr heq hp,H]
  have hUDN : partialU B (partialV B (N f)) p =
      partialV B (N (N f)) p+partialV B b p*partialV B (N f) p+
        b p*partialV B (partialV B (N f)) p := by
    dsimp only [N] at hcommN
    linarith only [hcommN]
  have hUD : partialU B (partialV B f) p =
      partialV B (N f) p+partialV B b p*partialV B f p+
        b p*partialV B (partialV B f) p := by
    dsimp only [N] at hcomm
    linarith only [hcomm]
  rw [hUDN,hUDD,hUD]
  dsimp only [J,K,N]
  ring

end CriticalCollapse.RiEps
