module

public import CriticalCollapse.Proofs.RiEps.BondiFieldBridge
public import CriticalCollapse.Proofs.RiEps.BondiWeighted
public import CriticalCollapse.Proofs.Cont180.DnAlgebra2

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.2): second radial conversion
for frozen spacetime derivatives on the actual Bondi image. This is the
chain rule at every point, including the source boundary. -/
theorem bondiRadial_second_pullback {D : Set (ℝ × ℝ)} {r f F : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hB : UniqueDiffOn ℝ (Gt36.bondiMap r '' D))
    (hr : ContDiffOn ℝ 2 r D) (hf : ContDiffOn ℝ 2 f D)
    (hF : ContDiffOn ℝ 2 F (Gt36.bondiMap r '' D))
    (heq : EqOn (fun q => F (Gt36.bondiMap r q)) f D)
    (hP : ∀ q ∈ D, partialV D r q ≠ 0) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV (Gt36.bondiMap r '' D) (partialV (Gt36.bondiMap r '' D) F) (Gt36.bondiMap r p) =
      partialV D (partialV D f) p/(partialV D r p)^2-
      partialV D (partialV D r) p*partialV D f p/(partialV D r p)^3 := by
  let B := Gt36.bondiMap r '' D
  have e1 : EqOn (fun q => partialV B F (Gt36.bondiMap r q))
      (fun q => partialV D f q/partialV D r q) D := by
    intro q hq
    have H := (Gt36.gt36_conversion_identities hD hq
      (hr.differentiableOn (by norm_num) q hq)
      (hF.differentiableOn (by norm_num) _ (mem_image_of_mem _ hq)) (hP q hq)).1
    rwa [partialV_congr heq hq] at H
  have hFr : ContDiffOn ℝ 1 (partialV B F) B := contDiffOn_partialV hF hB
  have H := (Gt36.gt36_chain_rule hD hp
    (hr.differentiableOn (by norm_num) p hp)
    (hFr.differentiableOn (by norm_num) _ (mem_image_of_mem _ hp))).2
  rw [partialV_congr e1 hp, Cont180.partialV_div' (hD p hp) (hP p hp)
    (differentiableWithinAt_partialV hf hD hp)
    (differentiableWithinAt_partialV hr hD hp)] at H
  have hPn := hP p hp
  dsimp only [B] at H
  field_simp
  field_simp at H
  nlinarith only [H]

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.2): third radial conversion
uses finite C3 fields and radius, and genuine within-domain derivatives
on both coordinate images. -/
theorem bondiRadial_third_pullback {D : Set (ℝ × ℝ)} {r f F : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hB : UniqueDiffOn ℝ (Gt36.bondiMap r '' D))
    (hr : ContDiffOn ℝ 3 r D) (hf : ContDiffOn ℝ 3 f D)
    (hF : ContDiffOn ℝ 3 F (Gt36.bondiMap r '' D))
    (heq : EqOn (fun q => F (Gt36.bondiMap r q)) f D)
    (hP : ∀ q ∈ D, partialV D r q ≠ 0) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV (Gt36.bondiMap r '' D)
      (partialV (Gt36.bondiMap r '' D) (partialV (Gt36.bondiMap r '' D) F)) (Gt36.bondiMap r p) =
      partialV D (partialV D (partialV D f)) p/(partialV D r p)^3-
      3*partialV D (partialV D r) p*partialV D (partialV D f) p/(partialV D r p)^4-
      partialV D (partialV D (partialV D r)) p*partialV D f p/(partialV D r p)^4+
      3*(partialV D (partialV D r) p)^2*partialV D f p/(partialV D r p)^5 := by
  let B := Gt36.bondiMap r '' D
  let P := partialV D r
  let a := partialV D f
  let h := partialV D P
  let b := partialV D a
  have e2 : EqOn (fun q => partialV B (partialV B F) (Gt36.bondiMap r q))
      (fun q => b q/(P q)^2-h q*a q/(P q)^3) D := by
    intro q hq
    exact bondiRadial_second_pullback hD hB (hr.of_le (by norm_num))
      (hf.of_le (by norm_num)) (hF.of_le (by norm_num)) heq hP hq
  have hF1 : ContDiffOn ℝ 2 (partialV B F) B := contDiffOn_partialV hF hB
  have hF2 : ContDiffOn ℝ 1 (partialV B (partialV B F)) B := contDiffOn_partialV hF1 hB
  have dP := differentiableWithinAt_partialV (hr.of_le (by norm_num)) hD hp
  have da := differentiableWithinAt_partialV (hf.of_le (by norm_num)) hD hp
  have dh := differentiableWithinAt_partialV (contDiffOn_partialV hr hD) hD hp
  have db := differentiableWithinAt_partialV (contDiffOn_partialV hf hD) hD hp
  have hPn : P p ≠ 0 := hP p hp
  have hp2 := partialV_eq_of_hasFDerivWithinAt (dP.hasFDerivWithinAt.pow 2) (hD p hp)
  have hp3 := partialV_eq_of_hasFDerivWithinAt (dP.hasFDerivWithinAt.pow 3) (hD p hp)
  simp only [smul_apply,smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,pow_one,
    Nat.reduceSub] at hp2 hp3
  change partialV D (fun q => (P q)^2) p = 2*P p*h p at hp2
  change partialV D (fun q => (P q)^3) p = 3*(P p)^2*h p at hp3
  have d1 : DifferentiableWithinAt ℝ (fun q => b q/(P q)^2) D p :=
    Cont180.dwa_div db (dP.pow 2) (pow_ne_zero 2 hPn)
  have d2 : DifferentiableWithinAt ℝ (fun q => h q*a q/(P q)^3) D p :=
    Cont180.dwa_div (dh.mul da) (dP.pow 3) (pow_ne_zero 3 hPn)
  have H := (Gt36.gt36_chain_rule hD hp (hr.differentiableOn (by norm_num) p hp)
    (hF2.differentiableOn (by norm_num) _ (mem_image_of_mem _ hp))).2
  rw [partialV_congr e2 hp,
    partialV_sub (hD p hp) d1 d2,
    Cont180.partialV_div' (f := b) (g := fun q => (P q)^2)
      (hD p hp) (pow_ne_zero 2 hPn) db (dP.pow 2),
    Cont180.partialV_div' (f := fun q => h q*a q) (g := fun q => (P q)^3)
      (hD p hp) (pow_ne_zero 3 hPn) (dh.mul da) (dP.pow 3),
    partialV_mul (hD p hp) dh da,hp2,hp3] at H
  dsimp only [B,P,a,h,b] at H hPn ⊢
  field_simp
  field_simp at H
  nlinarith only [H]

end CriticalCollapse.RiEps
