module

public import CriticalCollapse.Proofs.RiEps.GammaTransport
public import CriticalCollapse.Proofs.Ria279.F2Products

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-BC3 (S_v): the within-domain
v derivative of the source coefficient S=r a^2/p. -/
theorem gammaCoefficient_partialV
    {D : Set (ℝ × ℝ)} {r a P : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hD : UniqueDiffWithinAt ℝ D q)
    (dr : DifferentiableWithinAt ℝ r D q) (da : DifferentiableWithinAt ℝ a D q)
    (dP : DifferentiableWithinAt ℝ P D q) (hP : P q ≠ 0) :
    partialV D (fun t => r t*(a t)^2/P t) q =
      (partialV D r q*(a q)^2 + 2*r q*a q*partialV D a q)/P q -
        r q*(a q)^2*partialV D P q/(P q)^2 := by
  rw [Cont180.partialV_div' (f := fun t => r t*(a t)^2) (g := P)
      hD hP (dr.mul (da.pow 2)) dP,
    partialV_mul (f := r) (g := fun t => (a t)^2) hD dr (da.pow 2),
    partialV_sq hD da]
  field_simp

/-- Graph node RIE-BC3 (S_vv):
the full S_vv expansion follows from finite C3 regularity and the frozen
within-domain product and quotient rules. No commuted identity is assumed. -/
theorem gammaCoefficient_secondV
    {D : Set (ℝ × ℝ)} {r phi : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 3 r D)
    (hphi : ContDiffOn ℝ 3 phi D)
    (hP : ∀ q ∈ D, partialV D r q ≠ 0) {z : ℝ × ℝ} (hz : z ∈ D) :
    let P := partialV D r
    let Q := partialV D r
    let a := partialV D phi
    let b := partialV D a
    let k := partialV D P
    partialV D (partialV D (fun t => r t*(a t)^2/P t)) z =
      partialV D Q z*(a z)^2/P z+4*Q z*a z*b z/P z+
      2*r z*((b z)^2+a z*partialV D b z)/P z-
      2*(Q z*(a z)^2+2*r z*a z*b z)*k z/(P z)^2-
      r z*(a z)^2*partialV D k z/(P z)^2+
      2*r z*(a z)^2*(k z)^2/(P z)^3 := by
  dsimp only
  let P := partialV D r
  let Q := partialV D r
  let a := partialV D phi
  let b := partialV D a
  let k := partialV D P
  have hr2 : ContDiffOn ℝ 2 r D := hr.of_le (by norm_num)
  have hP2 : ContDiffOn ℝ 2 P D := contDiffOn_partialV (n := 2) (hr.of_le (by norm_num)) hD
  have ha2 : ContDiffOn ℝ 2 a D := contDiffOn_partialV (n := 2) (hphi.of_le (by norm_num)) hD
  have dr := (hr.differentiableOn (by norm_num)) z hz
  have dP := (hP2.differentiableOn (by norm_num)) z hz
  have da := (ha2.differentiableOn (by norm_num)) z hz
  have dQ := differentiableWithinAt_partialV hr2 hD hz
  have db := differentiableWithinAt_partialV ha2 hD hz
  have dk := differentiableWithinAt_partialV hP2 hD hz
  have hPn : P z ≠ 0 := hP z hz
  have hfirst : EqOn (partialV D (fun t => r t*(a t)^2/P t))
      (fun t => (Q t*(a t)^2+2*r t*a t*b t)/P t-r t*(a t)^2*k t/(P t)^2) D := by
    intro t ht
    exact gammaCoefficient_partialV (hD t ht)
      ((hr.differentiableOn (by norm_num)) t ht)
      ((ha2.differentiableOn (by norm_num)) t ht)
      ((hP2.differentiableOn (by norm_num)) t ht) (hP t ht)
  have dn1 : DifferentiableWithinAt ℝ (fun t => Q t*(a t)^2+2*r t*a t*b t) D z :=
    (dQ.mul (da.pow 2)).add (((dr.const_mul 2).mul da).mul db)
  have dn2 : DifferentiableWithinAt ℝ (fun t => r t*(a t)^2*k t) D z :=
    (dr.mul (da.pow 2)).mul dk
  have hn1 := partialV_eq_of_hasFDerivWithinAt
    (((dQ.hasFDerivWithinAt.mul (da.hasFDerivWithinAt.pow 2)).add
      (((dr.hasFDerivWithinAt.const_mul 2).mul da.hasFDerivWithinAt).mul db.hasFDerivWithinAt)))
    (hD z hz)
  have hn2 := partialV_eq_of_hasFDerivWithinAt
    ((dr.hasFDerivWithinAt.mul (da.hasFDerivWithinAt.pow 2)).mul dk.hasFDerivWithinAt)
    (hD z hz)
  simp only [add_apply,smul_apply,smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,Pi.mul_apply,pow_one,
    Nat.reduceSub] at hn1 hn2
  change partialV D (fun t => Q t*(a t)^2+2*r t*a t*b t) z = _ at hn1
  change partialV D (fun t => r t*(a t)^2*k t) z = _ at hn2
  rw [partialV_congr hfirst hz,
    partialV_sub (f := fun t => (Q t*(a t)^2+2*r t*a t*b t)/P t)
      (g := fun t => r t*(a t)^2*k t/(P t)^2) (hD z hz)
      (Cont180.dwa_div dn1 dP hPn) (Cont180.dwa_div dn2 (dP.pow 2) (pow_ne_zero 2 hPn)),
    Cont180.partialV_div' (hD z hz) hPn dn1 dP,
    Cont180.partialV_div' (g := fun t => (P t)^2)
      (hD z hz) (pow_ne_zero 2 hPn) dn2 (dP.pow 2),
    hn1,hn2,partialV_sq (hD z hz) dP]
  simp only [P,Q,a,b,k,partialV] at hPn ⊢
  field_simp
  ring


/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.3): the second and third
outgoing gamma jets follow from G_v=G S with finite C3/C2 regularity.
No lapse derivative or higher scalar derivative enters the identities. -/
theorem gammaTransport_radialJets
    {D : Set (ℝ × ℝ)} {G S : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hG : ContDiffOn ℝ 3 G D)
    (hS : ContDiffOn ℝ 2 S D)
    (heq : EqOn (partialV D G) (fun q => G q*S q) D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialV D G) p = G p*(partialV D S p+(S p)^2) ∧
    partialV D (partialV D (partialV D G)) p =
      G p*(partialV D (partialV D S) p+3*S p*partialV D S p+(S p)^3) := by
  have dG := (hG.differentiableOn (by norm_num)) p hp
  have dS := (hS.differentiableOn (by norm_num)) p hp
  have h2 (q : ℝ × ℝ) (hq : q ∈ D) :
      partialV D (partialV D G) q = G q*(partialV D S q+(S q)^2) := by
    rw [partialV_congr heq hq,
      partialV_mul (hD q hq)
        ((hG.differentiableOn (by norm_num)) q hq)
        ((hS.differentiableOn (by norm_num)) q hq),heq hq]
    ring
  refine ⟨h2 p hp,?_⟩
  have h3eq : EqOn (partialV D (partialV D G))
      (partialV D (fun q => G q*S q)) D := fun q hq => partialV_congr heq hq
  rw [partialV_congr h3eq hp,
    Ria279.ribF2_secondProduct hD (hG.of_le (by norm_num)) hS hp,
    h2 p hp,heq hp]
  ring

end CriticalCollapse.RiEps
