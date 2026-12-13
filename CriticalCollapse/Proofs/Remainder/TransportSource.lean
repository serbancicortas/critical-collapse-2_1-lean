module

public import CriticalCollapse.Proofs.Remainder.TransportCalculus

@[expose] public section
namespace CriticalCollapse.Remainder
open Set DoubleNull Phia285 Ri211

/-- R1F-TRANS4 (REGION-I-FOURTH L289): the full third outgoing
derivative of the three-factor transport source, without dropping a
Leibniz term. Constants are chosen before the domain and fields. -/
theorem weighted_three {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    {f g h : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f D)
    (hg : ContDiffOn ℝ 3 g D) (hh : ContDiffOn ℝ 3 h D)
    {p : ℝ × ℝ} (hp : p ∈ D) {U V A B C a b c d e z : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hVU : V ≤ U)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hF : ∀ i ≤ 3, |((partialV D)^[i] f) p| ≤ A*(U^a*V^(b-(i:ℝ))))
    (hG : ∀ i ≤ 3, |((partialV D)^[i] g) p| ≤ B*(U^c*V^(d-(i:ℝ))))
    (hH : ∀ i ≤ 3, |((partialV D)^[i] h) p| ≤ C*(U^e*V^(z-(i:ℝ)))) :
    |((partialV D)^[3] (fun q => (f q*g q)*h q)) p| ≤
      64*A*B*C*(U^(a+c+e)*V^(b+d+z-3)) := by
  have hfg := weighted_leibniz hD hf hg hp hU hV hVU hA hB hF hG
  have H := weighted_leibniz hD (hf.mul hg) hh hp hU hV hVU
    (by positivity : 0 ≤ 8*A*B) hC hfg hH 3 (by omega)
  convert H using 1 <;> push_cast <;> ring

/-- R1F-TRANS4, off-centre source helper (REGION-I-FOURTH L289).
The hypotheses are the pointwise jets used in the Leibniz estimate;
the outgoing derivatives remain those on the original domain. -/
theorem transport_source_scale {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    {r φ : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 4 r D) (hf : ContDiffOn ℝ 4 φ D)
    (hrpos : ∀ p ∈ D, p.1 < p.2 → 0 < r p)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpc : p.1 < p.2)
    {U V A B C : ℝ} (hU : 0 < U) (hV : 0 < V) (hVU : V ≤ U)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hR : ∀ i ≤ 3, |((partialV D)^[i] (partialV D r)) p| ≤ A*V^(-(i:ℝ)))
    (hF : ∀ i ≤ 3, |((partialV D)^[i] (partialU D φ)) p| ≤ B*(U^(-1:ℝ)*V^(-(i:ℝ))))
    (hZ : ∀ i ≤ 3, |((partialV D)^[i] (fun q => (Real.sqrt (r q))⁻¹)) p| ≤
      C*(U^(-(1/2:ℝ))*V^(-(i:ℝ)))) :
    |((partialV D)^[3] (fun q => partialV D r q*partialU D φ q/(2*Real.sqrt (r q)))) p| ≤
      32*A*B*C*(U^(-(3/2:ℝ))*V^(-3:ℝ)) := by
  let O := {q : ℝ × ℝ | q.1 < q.2}
  let E := D ∩ O
  have hO : IsOpen O := isOpen_lt continuous_fst continuous_snd
  have hE : UniqueDiffOn ℝ E := hD.inter hO
  have hED : E ⊆ D := inter_subset_left
  have hpE : p ∈ E := ⟨hp,hpc⟩
  have ha : ContDiffOn ℝ 3 (partialV D r) E := (Calc.contDiffOn_partialV hD hr).mono hED
  have hb : ContDiffOn ℝ 3 (partialU D φ) E := (Calc.contDiffOn_partialU hD hf).mono hED
  have hz : ContDiffOn ℝ 3 (fun q => (Real.sqrt (r q))⁻¹) E :=
    Trans.h4c_root_cd ((hr.of_le (by norm_num)).mono hED)
      (fun q hq => hrpos q hq.1 hq.2)
  have ea := Ria279.iteratedV_inter_open6 (D := D) hO (partialV D r)
  have eb := Ria279.iteratedV_inter_open6 (D := D) hO (partialU D φ)
  have ez := Ria279.iteratedV_inter_open6 (D := D) hO (fun q => (Real.sqrt (r q))⁻¹)
  have H := weighted_three hE ha hb hz hpE hU hV hVU hA hB hC
    (a := 0) (b := 0) (c := -1) (d := 0) (e := -(1/2)) (z := 0)
    (fun i hi => by rw [ea i hpE]; simpa using hR i hi)
    (fun i hi => by rw [eb i hpE]; simpa using hF i hi)
    (fun i hi => by rw [ez i hpE]; simpa using hZ i hi)
  let G := fun q => (partialV D r q*partialU D φ q)*(Real.sqrt (r q))⁻¹
  have hG : ContDiffOn ℝ 3 G E := (ha.mul hb).mul hz
  have heq : (fun q => partialV D r q*partialU D φ q/(2*Real.sqrt (r q))) =
      fun q => (1/2:ℝ)*G q := by funext q; dsimp [G]; ring
  rw [← Ria279.iteratedV_inter_open6 hO _ 3 hpE, heq,
    Trans.h4c_iter_const_mul hE (1/2) 3 hG hpE, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  have he : (0:ℝ)+ -1+ -(1/2) = -(3/2) := by norm_num
  dsimp only [G]
  rw [he] at H
  norm_num only [zero_add, add_zero, Nat.cast_ofNat] at H
  linarith only [H]

/-- R1F-TRANS4 (REGION-I-FOURTH L285): the actual transport
segment ends at the centre-strip edge and stays inside the transport region. -/
theorem transport_segment {c Λ uIn δ : ℝ} (hc : 0 < c^2)
    (hK : 0 < R1fu287.r1fK c |Λ|) (hδ : 0 < δ) (hδ1 : δ ≤ 1/2)
    {p : ℝ × ℝ} (hp : p ∈ regionI c Λ uIn) (hv : p.2 < 0)
    (hx : p.2/p.1 ≤ 1-δ) :
    let a := p.2/(1-δ)
    p.1 ≤ a ∧ a < p.2 ∧ p.2/a = 1-δ ∧
    ∀ x ∈ Icc p.1 a, (x,p.2) ∈ regionI c Λ uIn ∧ p.2/x ≤ 1-δ := by
  intro a
  have hu := hp.2.1
  have hd : 0 < 1-δ := by linarith
  have hpa : p.1 ≤ a := (le_div_iff₀ hd).mpr (by simpa only [mul_comm] using (div_le_iff_of_neg hu).mp hx)
  have hav : a < p.2 := (div_lt_iff₀ hd).mpr (by nlinarith)
  have ha0 : a < 0 := hav.trans hv
  have hratio : p.2/a = 1-δ := by dsimp [a]; field_simp [hv.ne,hd.ne']
  refine ⟨hpa,hav,hratio,?_⟩
  have hpK : p ∈ regionK (c^2) (R1fu287.r1fK c |Λ|) uIn := by
    rwa [← R1fu287.regionI_eq_regionK_r1fK hc]
  intro x hxI
  have hx0 : x < 0 := hxI.2.trans_lt ha0
  have hxv : x ≤ p.2 := hxI.2.trans hav.le
  have hxR : (x,p.2) ∈ regionK (c^2) (R1fu287.r1fK c |Λ|) uIn :=
    Ri211.riaEs_region_triangle (sq_nonneg c) hK hpK ⟨hxI.1,hxv,le_rfl⟩
  refine ⟨?_,?_⟩
  · rwa [R1fu287.regionI_eq_regionK_r1fK hc]
  · apply (div_le_iff_of_neg hx0).mpr
    have H := (le_div_iff₀ hd).mp hxI.2
    simpa only [mul_comm] using H

end CriticalCollapse.Remainder
