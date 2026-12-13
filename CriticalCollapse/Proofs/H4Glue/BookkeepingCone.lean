module

public import CriticalCollapse.Proofs.H4Glue.DomainBookkeeping
public import CriticalCollapse.Proofs.B0.Regions

@[expose] public section
namespace CriticalCollapse.H4Glue
open Set MeasureTheory Upg277

/-- Graph node H4-RII#exponent-bookkeeping, physical fixed-cone
consumer (H4MG-CLOSE L15–69). The conclusion includes BOTH the
K(u)+|V|^beta estimate and its fixed-u min(0,beta) consequence, all
real-n non-worst/no-log certificates, exceptional-row membership and
the exact exceptional exponent. The coefficient precedes V and the
interval starts at the actual source matching curve. The sixteen lower
source rows remain analytic SOURCE inputs: they are not named or
represented as a full B0-IN41 predecessor conclusion. The physical
source, fourth-radius estimate, measurability and integral are derived. -/
theorem h4Rii_bookkeeping_fixed_cone_of_source_rows
    {n : ℕ} (hn : 4 ≤ n) {Λ uin u C c0 : ℝ}
    (hΛ : Λ < 0) (hu : u ∈ Ico uin 0) (hu1 : |u| ≤ 1)
    (hP1 : |uin| < Elem.b0K n Λ ^ (-(1/(Elem.b0c n^2+1))))
    (hC : 2 ≤ C) (hc0 : 0 < c0)
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {curve : ℝ → ℝ}
    (hsol : IsDoubleNullSolution 4 Λ D Ω r φ)
    (hD : D ⊆ closure (interior D)) (hr : ∀ p ∈ D, 0 < r p)
    (hcurve : ∀ V ∈ Ico (B0.b0VC n Λ u) 0, u ≤ curve V)
    (hcurve0 : ∀ V ∈ Ico (B0.b0VC n Λ u) 0, curve V < 0)
    (hray : ∀ V ∈ Ico (B0.b0VC n Λ u) 0, ∀ t ∈ Icc u (curve V), (t,V) ∈ D)
    (hcomparability : ∀ V ∈ Ico (B0.b0VC n Λ u) 0,
      c0*|V|^(4*(n:ℝ)^2/(6*(n:ℝ)-1)) ≤ |curve V|)
    (hrad : ∀ V ∈ Ico (B0.b0VC n Λ u) 0, ∀ t ∈ Icc u (curve V), |t|/4 ≤ r (t,V))
    (hsourceRows : ∀ V ∈ Ico (B0.b0VC n Λ u) 0, ∀ t ∈ Icc u (curve V),
      let c2 := (2*(n:ℝ)-1)/(2*(n:ℝ))
      |(partialU D φ (t,V))| ≤ C*(sourceMonomial |t| |V| |curve V| (-1,0,0)+sourceMonomial |t| |V| |curve V| (1-c2*(c2+1),0,0)) ∧
      |(((partialV D)^[1] r) (t,V))| ≤ C*(sourceMonomial |t| |V| |curve V| (c2+2,0,0)+sourceMonomial |t| |V| |curve V| (0,2*(n:ℝ)-1,0)) ∧
      |(((partialV D)^[2] r) (t,V))| ≤ C*(sourceMonomial |t| |V| |curve V| (2*c2+3,0,0)+sourceMonomial |t| |V| |curve V| (c2+2,(n:ℝ)-1,-1/2)+sourceMonomial |t| |V| |curve V| (0,2*(n:ℝ)-2,0)) ∧
      |(((partialV D)^[3] r) (t,V))| ≤ C*(sourceMonomial |t| |V| |curve V| (3*c2+4,0,0)+sourceMonomial |t| |V| |curve V| (c2+2,(n:ℝ)-2,-1/2)+sourceMonomial |t| |V| |curve V| (0,2*(n:ℝ)-3,0)) ∧
      |(partialU D r (t,V))| ≤ C*(sourceMonomial |t| |V| |curve V| (0,0,0)) ∧
      |(((partialV D)^[1] (partialU D r)) (t,V))| ≤ C*(sourceMonomial |t| |V| |curve V| (c2+1,0,0)) ∧
      |(((partialV D)^[2] (partialU D r)) (t,V))| ≤ C*(sourceMonomial |t| |V| |curve V| (2*c2+2,0,0)+sourceMonomial |t| |V| |curve V| (c2+1,(n:ℝ)-1,-1/2)) ∧
      |(((partialV D)^[1] φ) (t,V))| ≤ C*(sourceMonomial |t| |V| |curve V| (-1/2,(n:ℝ)-1,0)+sourceMonomial |t| |V| |curve V| (c2+1,0,0)) ∧
      |(((partialV D)^[1] (partialU D φ)) (t,V))| ≤ C*(sourceMonomial |t| |V| |curve V| (-3/2,(n:ℝ)-1,0)+sourceMonomial |t| |V| |curve V| (c2,0,0)) ∧
      |(((partialV D)^[2] φ) (t,V))| ≤ C*(sourceMonomial |t| |V| |curve V| (-1/2,(n:ℝ)-2,0)+sourceMonomial |t| |V| |curve V| (2*c2+2,0,0)) ∧
      |(((partialV D)^[2] (partialU D φ)) (t,V))| ≤ C*(sourceMonomial |t| |V| |curve V| (-3/2,(n:ℝ)-2,0)+sourceMonomial |t| |V| |curve V| (2*c2+1,0,0)) ∧
      |(((partialV D)^[3] φ) (t,V))| ≤ C*(sourceMonomial |t| |V| |curve V| (3*c2+3,0,0)+sourceMonomial |t| |V| |curve V| (-1/2,(n:ℝ)-3,0)+sourceMonomial |t| |V| |curve V| (c2+1,(n:ℝ)-2,-1/2)) ∧
      |r (t,V)| ≤ C*(sourceMonomial |t| |V| |curve V| ((1),(0),(0))) ∧
      |((partialV D)^[1] (fun q => Real.log (Ω q))) (t,V)| ≤ C*(sourceMonomial |t| |V| |curve V| ((c2 + 1),(0),(0))+sourceMonomial |t| |V| |curve V| ((0),((n:ℝ) - 1),(-1/2))) ∧
      |((partialV D)^[2] (fun q => Real.log (Ω q))) (t,V)| ≤ C*(sourceMonomial |t| |V| |curve V| ((2*c2 + 2),(0),(0))+sourceMonomial |t| |V| |curve V| ((0),((n:ℝ) - 2),(-1/2))) ∧
      |((partialV D)^[3] (fun q => Real.log (Ω q))) (t,V)| ≤ C*(sourceMonomial |t| |V| |curve V| ((3*c2 + 3),(0),(0))+sourceMonomial |t| |V| |curve V| ((0),((n:ℝ) - 2),(-1/2))+sourceMonomial |t| |V| |curve V| ((-1/2),((n:ℝ) - 3),(0)))) :
    (∃ E : ℝ, 0 < E ∧ ∀ V ∈ Ico (B0.b0VC n Λ u) 0,
      (∫ t in u..curve V, |((partialV D)^[3]
        (fun p => partialV D r p*partialU D φ p/(2*Real.sqrt (r p)))) (t,V)|) ≤
        E*((((h4RiiMonomials n).map
          (fun m => if 0 < m.1+1 then |u|^(m.1+1) else 1)).sum)+|V|^(h4RiiBeta n))) ∧
    (∀ N : ℝ, 4 ≤ N → ∀ m ∈ h4RiiMonomials N,
      m.1+1 ≠ 0 ∧ (m ≠ (-(3/2),N-3,0) → 0 ≤ h4RiiIntegratedExponent N m)) ∧
    (∀ N : ℝ, 4 ≤ N →
      (-(3/2),N-3,0) ∈ h4RiiMonomials N ∧
      h4RiiIntegratedExponent N (-(3/2),N-3,0) = (4*N^2-19*N+3)/(6*N-1)) ∧
    (∃ B : ℝ, 0 < B ∧ ∀ V ∈ Ico (B0.b0VC n Λ u) 0,
      (∫ t in u..curve V, |((partialV D)^[3]
        (fun p => partialV D r p*partialU D φ p/(2*Real.sqrt (r p)))) (t,V)|) ≤
        B*(1+|V|^(min (0:ℝ) (h4RiiBeta n)))) := by
  have hnreal : (4:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨E,hE,hestimate⟩ := h4Rii_exponentBookkeeping_from_source_rows n c0 C hnreal hc0 hC
  let K := ((h4RiiMonomials n).map
    (fun m => if 0 < m.1+1 then |u|^(m.1+1) else 1)).sum
  have hK : 0 ≤ K := List.sum_nonneg (fun x hx => by
    obtain ⟨m,_,rfl⟩ := List.mem_map.mp hx
    split_ifs <;> positivity)
  have hu0 := hu.2
  have hP := (Elem.b0Par_P1 n hn hΛ (hu.1.trans_lt hu.2)).2 hP1 u hu
  have hcentre : -|u|^(1/(2*(n:ℝ))) ≤ B0.b0VC n Λ u :=
    (B0.b0Vchart_le_iff (by omega) hu.2 (B0.b0vC_neg n hΛ hu.2)).2 hP.le
  have ha : -1 ≤ B0.b0VC n Λ u := by
    have hpower : |u|^(1/(2*(n:ℝ))) ≤ 1 :=
      Real.rpow_le_one (abs_nonneg _) hu1 (by positivity)
    linarith only [hcentre,hpower]
  have hbound : ∀ V ∈ Ico (B0.b0VC n Λ u) 0,
      (∫ t in u..curve V, |((partialV D)^[3]
        (fun p => partialV D r p*partialU D φ p/(2*Real.sqrt (r p)))) (t,V)|) ≤
        E*(K+|V|^(h4RiiBeta n)) := by
    intro V hV
    have hnegU : -|u| = u := by rw [abs_of_neg hu0,neg_neg]
    have hnegW : -|curve V| = curve V := by rw [abs_of_neg (hcurve0 V hV),neg_neg]
    have hnegV : -|V| = V := by rw [abs_of_neg hV.2,neg_neg]
    have hV1 : |V| ≤ 1 := by rw [abs_of_neg hV.2]; linarith only [ha,hV.1]
    have hWU : |curve V| ≤ |u| := by
      rw [abs_of_neg (hcurve0 V hV),abs_of_neg hu0]
      linarith only [hcurve V hV]
    have hh := hestimate |u| |curve V| |V| D Λ Ω r φ (abs_pos.mpr hu0.ne) hu1
      (abs_pos.mpr hV.2.ne) hV1 (hcomparability V hV) hWU
      (Trans.isDoubleNullSolution_of_le hsol (by norm_num : 2 ≤ 4) (by norm_num)) hD hr
    rw [hnegU,hnegW,hnegV] at hh
    apply hh (hray V hV) (hrad V hV)
    · intro t ht
      exact (hsourceRows V hV t ht).1
    · intro t ht
      exact (hsourceRows V hV t ht).2.1
    · intro t ht
      exact (hsourceRows V hV t ht).2.2.1
    · intro t ht
      exact (hsourceRows V hV t ht).2.2.2.1
    · intro t ht
      exact (hsourceRows V hV t ht).2.2.2.2.1
    · intro t ht
      exact (hsourceRows V hV t ht).2.2.2.2.2.1
    · intro t ht
      exact (hsourceRows V hV t ht).2.2.2.2.2.2.1
    · intro t ht
      exact (hsourceRows V hV t ht).2.2.2.2.2.2.2.1
    · intro t ht
      exact (hsourceRows V hV t ht).2.2.2.2.2.2.2.2.1
    · intro t ht
      exact (hsourceRows V hV t ht).2.2.2.2.2.2.2.2.2.1
    · intro t ht
      exact (hsourceRows V hV t ht).2.2.2.2.2.2.2.2.2.2.1
    · intro t ht
      exact (hsourceRows V hV t ht).2.2.2.2.2.2.2.2.2.2.2.1
    · intro t ht
      exact (hsourceRows V hV t ht).2.2.2.2.2.2.2.2.2.2.2.2.1
    · intro t ht
      exact (hsourceRows V hV t ht).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · intro t ht
      exact (hsourceRows V hV t ht).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · intro t ht
      exact (hsourceRows V hV t ht).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨⟨E,hE,hbound⟩,?_,?_,?_⟩
  · intro N hN m hm
    obtain ⟨hlog,hother⟩ := h4Rii_monomials_certificate hN m hm
    exact ⟨hlog,fun hne => hother.resolve_right hne⟩
  · intro N hN
    refine ⟨?_,?_⟩
    · norm_num [h4RiiMonomials]
    · unfold h4RiiIntegratedExponent
      norm_num only [Prod.fst,Prod.snd, show ¬(0:ℝ) < -(3/2)+1 by norm_num,ite_false]
      calc _ = N-3-(4*N^2/(6*N-1))/2 := by ring
        _ = (4*N^2-19*N+3)/(6*N-1) := h4Rii_beta_identity hN
  · refine ⟨E*(K+1),by positivity,?_⟩
    intro V hV
    have hV1 : |V| ≤ 1 := by rw [abs_of_neg hV.2]; linarith only [ha,hV.1]
    have hp : |V|^(h4RiiBeta n) ≤ |V|^(min (0:ℝ) (h4RiiBeta n)) :=
      Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hV.2.ne) hV1 (min_le_right _ _)
    have hpow : 0 ≤ |V|^(min (0:ℝ) (h4RiiBeta n)) := by positivity
    calc _ ≤ E*(K+|V|^(h4RiiBeta n)) := hbound V hV
      _ ≤ E*(K+1)*(1+|V|^(min (0:ℝ) (h4RiiBeta n))) := by
        have hs : K+|V|^(h4RiiBeta n) ≤ (K+1)*(1+|V|^(min (0:ℝ) (h4RiiBeta n))) := by
          nlinarith only [hp,mul_nonneg hK hpow]
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hs hE.le

end CriticalCollapse.H4Glue
