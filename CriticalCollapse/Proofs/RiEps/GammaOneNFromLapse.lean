module

public import CriticalCollapse.Proofs.RiEps.GammaOneNPrimitive
public import CriticalCollapse.Proofs.RiEps.GammaPureUJets

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-BCU ( §4): the sharp one-n
gamma list needs no assumed first-u gamma estimate or mixed radius
estimate. Both follow from the primitive radius equation, its first
outgoing derivative, and the first-u logarithmic lapse row. All
derivatives are within-domain and only finite C3 regularity is used. -/
theorem gammaOneN_from_scalarAndLapseRows (B M Lambda : ℝ)
    (hB : 0 ≤ B) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ},
      IsDoubleNullSolution 3 Lambda D O r phi → IsCompact D →
      D ⊆ closure (interior D) →
      (∀ u : ℝ, ({v : ℝ | (u,v) ∈ D}).OrdConnected) →
      (∀ q ∈ D, 1/4 ≤ partialV D r q) →
      ∀ {p : ℝ × ℝ}, p ∈ D → ∀ {U V X s : ℝ},
      0 < U → 0 < V → V ≤ U → 0 ≤ X → X = U/V →
      0 ≤ r p → r p ≤ U → |partialU D r p| ≤ 1 → |partialV D r p| ≤ 1 →
      (r p)^2*X^s ≤ M → r p*U*X^s ≤ M →
      |O p/partialV D r p| ≤ B*X^s →
      |partialU D (fun q => Real.log (O q)) p| ≤ B/U →
      |partialV D O p| ≤ B*X^s/V →
      |partialV D phi p| ≤ B*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2)) →
      |partialU D (partialV D phi) p| ≤ B*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2))/U →
      |partialV D (partialV D phi) p| ≤ B*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2))/V →
      |partialV D (partialV D (partialV D phi)) p| ≤
        B*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2))/V^2 →
      |partialV D (partialU D (partialV D phi)) p| ≤
        B*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2))/(U*V) →
      |partialV D (partialV D r) p| ≤ B/V →
      |partialV D (partialV D (partialV D r)) p| ≤ B/V^2 →
      let chart := Gt36.bondiMap r
      let BE := chart '' D
      let inv := Function.invFunOn chart D
      let GB := fun q => O (inv q)/partialV D r (inv q)
      let bar := fun q => -2*partialU D r (inv q)
      let N := fun q => BondiConv2.bondiN BE (bar q) GB q
      |N (chart p)| ≤ C*X^s/U ∧
      |partialV BE N (chart p)| ≤ C*X^s/(U*V) ∧
      |partialV BE (partialV BE N) (chart p)| ≤ C*X^s/(U*V^2) := by
  let l := |Lambda/2|
  let K := 1+B+B*(B+l*B*M)+2*l*B
  have hl : 0 ≤ l := abs_nonneg _
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hBK : B ≤ K := by
    dsimp only [K]
    linarith only [show 0 ≤ B*(B+l*B*M) by positivity,show 0 ≤ 2*l*B by positivity]
  have hGK : B*(B+l*B*M) ≤ K := by
    dsimp only [K]
    linarith only [hB,show 0 ≤ 2*l*B by positivity]
  have hRK : l*B ≤ K := by
    dsimp only [K]
    linarith only [hB,show 0 ≤ B*(B+l*B*M) by positivity,show 0 ≤ l*B by positivity]
  have hR2K : 2*l*B ≤ K := by
    dsimp only [K]
    linarith only [hB,show 0 ≤ B*(B+l*B*M) by positivity]
  obtain ⟨C,hC,H⟩ := gammaOneN_from_primitiveRows K M hK hM
  refine ⟨C,hC,?_⟩
  intro D O r phi hs hcompact hclosure hsections hP p hp U V X s
    hU hV hVU hX hXV hr0 hrU hQ hPv hr2 hrUX hg hLu hOv ha hb hc hd he hh hj
    chart BE inv GB bar N
  let G := fun q => O q/partialV D r q
  have hXs : 0 ≤ X^s := Real.rpow_nonneg hX s
  have hPpos : ∀ q ∈ D, 0 < partialV D r q := by
    intro q hq
    linarith only [hP q hq]
  have hRA : r p*X^s ≤ M/U := (le_div_iff₀ hU).2 (by nlinarith only [hrUX])
  have hG : ContDiffOn ℝ 3 G D := hs.2.2.1.div
    (contDiffOn_partialV hs.2.2.2.1 hs.2.1) (fun q hq => (hPpos q hq).ne')
  have hGpos : ∀ q ∈ D, 0 < G q := fun q hq =>
    div_pos (hs.2.2.2.2.2.1 q hq) (hPpos q hq)
  have hlog := gamma_logU_of_solution hs hPpos hp
  have hlogB : |partialU D (fun q => Real.log (G q)) p| ≤ (B+l*B*M)/U := by
    rw [hlog]
    calc
      _ ≤ |partialU D (fun q => Real.log (O q)) p|+l*|G p| *r p := by
        simpa only [abs_mul,abs_of_nonneg hr0] using abs_sub
          (partialU D (fun q => Real.log (O q)) p) ((Lambda/2)*G p*r p)
      _ ≤ B/U+l*(B*X^s)*r p := by gcongr
      _ = B/U+l*B*(r p*X^s) := by ring
      _ ≤ B/U+l*B*(M/U) := by gcongr
      _ = _ := by ring
  have hGu : |partialU D G p| ≤ (B*(B+l*B*M))*X^s/U := by
    rw [(gamma_pureU_log_jets hs.2.1 hG hGpos hp).1,abs_mul]
    calc
      _ ≤ (B*X^s)*((B+l*B*M)/U) := by gcongr
      _ = _ := by ring
  have hO : |O p| ≤ B*X^s := by
    have hval : O p = G p*partialV D r p := by dsimp [G]; field_simp [(hPpos p hp).ne']
    rw [hval,abs_mul]
    exact (mul_le_mul hg hPv (abs_nonneg _) (by positivity)).trans (by ring_nf; exact le_rfl)
  have heq : EqOn (partialU D (partialV D r)) (fun q => (Lambda/2)*O q*r q) D := by
    intro q hq
    have Hr := (hs.2.2.2.2.2.2 q hq).2.1
    linarith only [Hr]
  have hk : |partialU D (partialV D r) p| ≤ (l*B)*r p*X^s := by
    rw [heq hp,abs_mul,abs_mul,abs_of_nonneg hr0]
    calc
      _ ≤ l*(B*X^s)*r p := by gcongr
      _ = _ := by ring
  have hell : |partialV D (partialU D (partialV D r)) p| ≤ (2*l*B)*X^(s+1) := by
    have dO := (hs.2.2.1.differentiableOn (by norm_num)) p hp
    have dr := (hs.2.2.2.1.differentiableOn (by norm_num)) p hp
    rw [partialV_congr heq hp,partialV_mul (f := fun q => (Lambda/2)*O q) (g := r)
      (hs.2.1 p hp) (dO.const_mul _) dr,
      GT03.partialV_const_mul (Lambda/2) (hs.2.1 p hp) dO]
    calc
      _ ≤ l*|partialV D O p| *r p+l*|O p| *|partialV D r p| := by
        simpa only [abs_mul,abs_of_nonneg hr0] using abs_add_le
          ((Lambda/2)*partialV D O p*r p) ((Lambda/2)*O p*partialV D r p)
      _ ≤ l*(B*X^s/V)*U+l*(B*X^s)*1 := by gcongr
      _ = l*B*X^s*(U/V)+l*B*X^s := by ring
      _ ≤ l*B*X^s*(U/V)+l*B*X^s*(U/V) := by
        exact add_le_add le_rfl
          (le_mul_of_one_le_right (by positivity : 0 ≤ l*B*X^s) ((one_le_div hV).2 hVU))
      _ = (2*l*B)*X^(s+1) := by rw [Real.rpow_add (by rw [hXV]; positivity),Real.rpow_one,hXV]; ring
  exact H hs hcompact hclosure hsections hP hp hU hV hVU hX hXV hr0 hrU hQ hr2 hrUX
    (hg.trans (by gcongr)) (hGu.trans (by gcongr))
    (ha.trans (by gcongr)) (hb.trans (by gcongr)) (hc.trans (by gcongr))
    (hd.trans (by gcongr)) (he.trans (by gcongr)) (hh.trans (by gcongr))
    (hj.trans (by gcongr)) (hk.trans (by gcongr)) (hell.trans (by gcongr))

end CriticalCollapse.RiEps
