module

public import CriticalCollapse.Proofs.ExtOwnerC.Base
public import CriticalCollapse.Proofs.ExtOwnerC.NormalLimits
public import CriticalCollapse.Proofs.P51x289.Family

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set Filter Topology P51x289

/-- Graph node P51E3-BASE, analytic limit-transfer step
: all nine base row families pass from uniform
auxiliary bounds to the actual exterior limit. The hypotheses are the
literal six auxiliary estimates used in this analytic step, rather than
a node export: their derivation and instantiation remain separate.
The row constant is fixed before the domain and all fields. -/
theorem p51e3Base_pass_auxiliary_bounds (n k : ℕ) (Λ κ C_H C_P : ℝ)
    (hCH : 1 ≤ C_H) (hCP : 1 ≤ C_P) :
    ∃ C_B : ℝ, 1 ≤ C_B ∧ ∀ uIn V₀ : ℝ,
    uIn < 0 → |uIn| ≤ 1/2 → 0 < V₀ →
    C_P*V₀ ≤ Real.log 2/(2*C_H) →
    ∀ B : ExteriorBackground k n Λ κ C_H uIn,
    ∀ F : ExteriorAuxiliaryFamily B V₀,
    ∀ ΩE rE φE : ℝ × ℝ → ℝ,
    IsDoubleNullSolution k Λ (exterior uIn V₀) ΩE rE φE →
    localCkLimit k uIn V₀ F.lapse ΩE →
    localCkLimit (k+1) uIn V₀ F.radius rE →
    localCkLimit k uIn V₀ F.scalar φE →
    localCkLimit k uIn V₀ (fun ε p => Real.log (F.lapse ε p)) (fun p => Real.log (ΩE p)) →
    let w := Elem.b0c n^2+1
    (∀ ε : ℝ, 0 < ε → ε < -uIn → ∀ p ∈ exteriorAux uIn ε V₀,
      ∀ j : ℕ, j+1 ≤ k →
      |((partialV (exteriorAux uIn ε V₀))^[j] (F.scalar ε)) p-
        ((partialV B.domain)^[j] B.scalar) (p.1,0)| ≤
          C_P*p.2*|p.1|^(((j:ℝ)+1)*w)) →
    (∀ ε : ℝ, 0 < ε → ε < -uIn → ∀ p ∈ exteriorAux uIn ε V₀,
      ∀ j : ℕ, j+1 ≤ k →
      |partialU (exteriorAux uIn ε V₀) ((partialV (exteriorAux uIn ε V₀))^[j] (F.scalar ε)) p-
        partialU B.domain ((partialV B.domain)^[j] B.scalar) (p.1,0)| ≤
          C_P*p.2*|p.1|^(((j:ℝ)+1)*w-1)) →
    (∀ ε : ℝ, 0 < ε → ε < -uIn → ∀ p ∈ exteriorAux uIn ε V₀,
      |((partialV (exteriorAux uIn ε V₀))^[k] (F.scalar ε)) p| ≤ C_P*|p.1|^((k:ℝ)*w)) →
    (∀ ε : ℝ, 0 < ε → ε < -uIn → ∀ p ∈ exteriorAux uIn ε V₀,
      |((partialV (exteriorAux uIn ε V₀))^[k] (fun q => Real.log (F.lapse ε q))) p| ≤ C_P*|p.1|^((k:ℝ)*w)) →
    (∀ ε : ℝ, 0 < ε → ε < -uIn → ∀ p ∈ exteriorAux uIn ε V₀,
      |((partialV (exteriorAux uIn ε V₀))^[k+1] (F.radius ε)) p| ≤ C_P*|p.1|^(((k:ℝ)+1)*w+1)) →
    (∀ ε : ℝ, 0 < ε → ε < -uIn → ∀ p ∈ exteriorAux uIn ε V₀,
      |F.radius ε p+p.1/2| ≤ C_P*|p.1|^(w+1) ∧
      |partialU (exteriorAux uIn ε V₀) (F.radius ε) p+1/2| ≤ C_P*|p.1|^w ∧
      |partialV (exteriorAux uIn ε V₀) (F.radius ε) p-(κ/2)*|p.1|^(w+1)| ≤
        C_P*|p.1|^(w+1)*|p.1|^(2-Elem.b0alpha n) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ k →
        |((partialV (exteriorAux uIn ε V₀))^[i] (F.radius ε)) p| ≤ C_P*|p.1|^((i:ℝ)*w+1)) ∧
      (C_P⁻¹*|p.1|^(w-1) ≤ F.lapse ε p ∧ F.lapse ε p ≤ C_P*|p.1|^(w-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j+1 ≤ k →
        |((partialV (exteriorAux uIn ε V₀))^[j] (fun q => Real.log (F.lapse ε q))) p| ≤ C_P*|p.1|^((j:ℝ)*w))) →
    let D := exterior uIn V₀
    ∀ p ∈ D,
      (C_B⁻¹*|Real.log (-p.1)| ≤ |φE p| ∧ |φE p| ≤ C_B*|Real.log (-p.1)|) ∧
      (C_B⁻¹*|p.1|⁻¹ ≤ |partialU D φE p| ∧ |partialU D φE p| ≤ C_B*|p.1|⁻¹) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] φE) p| ≤ C_B*|p.1|^((j:ℝ)*w)) ∧
      |rE p+p.1/2| ≤ C_B*|p.1|^(w+1) ∧
      |partialU D rE p+1/2| ≤ C_B*|p.1|^w ∧
      |partialV D rE p-(κ/2)*|p.1|^(w+1)| ≤ C_B*|p.1|^(w+1)*|p.1|^(2-Elem.b0alpha n) ∧
      (∀ i : ℕ, i ≤ k+1 → |((partialV D)^[i] rE) p| ≤ C_B*|p.1|^((i:ℝ)*w+1)) ∧
      (C_B⁻¹*|p.1|^(w-1) ≤ ΩE p ∧ ΩE p ≤ C_B*|p.1|^(w-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] (fun q => Real.log (ΩE q))) p| ≤ C_B*|p.1|^((j:ℝ)*w)) := by
  let C_B := C_P+2*C_H+1
  have hBCP : C_P ≤ C_B := by dsimp [C_B]; linarith
  have hBCH : 2*C_H ≤ C_B := by dsimp [C_B]; linarith
  have hCPp : 0 < C_P := by linarith
  refine ⟨C_B,by dsimp [C_B]; linarith,?_⟩
  intro uIn V₀ huIn huIn1 hV hsmall B F ΩE rE φE hs hΩ hr hφ hl
  dsimp only
  intro hLow hDu hTop hLapse hRadius hPre p hp
  let w := Elem.b0c n^2+1
  let D := exterior uIn V₀
  have hk : 1 ≤ k := by have := hs.1; omega
  have hx : 0 < |p.1| := abs_pos.mpr hp.1.2.ne
  have hxu : |p.1| ≤ |uIn| := by
    rw [abs_of_neg hp.1.2,abs_of_neg huIn]
    linarith [hp.1.1]
  have hxhalf : |p.1| ≤ 1/2 := hxu.trans huIn1
  have hx1 : |p.1| ≤ 1 := by linarith
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hregφ := fun ε hε hεin => (F.solution ε hε hεin).2.2.2.2.1
  have hregr := fun ε hε hεin => (F.solution ε hε hεin).2.2.2.1
  have hregΩ := fun ε hε hεin => (F.solution ε hε hεin).2.2.1
  have hregl := fun ε hε hεin => (hregΩ ε hε hεin).log
    (fun q hq => ((F.solution ε hε hεin).2.2.2.2.2.1 q hq).ne')
  have hElog := hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have htφ (j : ℕ) (hj : j ≤ k) := localCkLimit_normal_tendsto hV hregφ hs.2.2.2.2.1 hφ hj hp
  have htr (j : ℕ) (hj : j ≤ k+1) := localCkLimit_normal_tendsto hV hregr hs.2.2.2.1 hr hj hp
  have htl (j : ℕ) (hj : j ≤ k) := localCkLimit_normal_tendsto hV hregl hElog hl hj hp
  have htΩ := localCkLimit_normal_tendsto hV hregΩ hs.2.2.1 hΩ (Nat.zero_le k) hp
  have htUφ := localCkLimit_partialU_tendsto hk hV hregφ hs.2.2.2.2.1 hφ hp
  have htUr := localCkLimit_partialU_tendsto (show 1 ≤ k+1 by omega) hV hregr hs.2.2.2.1 hr hp
  have hevent : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ ε < -uIn ∧ p ∈ exteriorAux uIn ε V₀ := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show 0 < -p.1 by linarith [hp.1.2])).filter_mono nhdsWithin_le_nhds] with ε hε hεu
    exact ⟨hε,by linarith [hp.1.1],⟨hp.1.1,by linarith⟩,hp.2⟩
  have hlow (j : ℕ) (hj : j+1 ≤ k) :
      |((partialV D)^[j] φE) p-((partialV B.domain)^[j] B.scalar) (p.1,0)| ≤
        C_P*V₀*|p.1|^(((j:ℝ)+1)*w) := by
    apply le_of_tendsto ((htφ j (by omega)).sub_const _).abs
    filter_upwards [hevent] with ε hε
    exact (hLow ε hε.1 hε.2.1 p hε.2.2 j hj).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp.2.2 hCPp.le) (by positivity))
  have hdu : |partialU D φE p-partialU B.domain B.scalar (p.1,0)| ≤ C_P*V₀*|p.1|^(w-1) := by
    apply le_of_tendsto (htUφ.sub_const _).abs
    filter_upwards [hevent] with ε hε
    have hh := hDu ε hε.1 hε.2.1 p hε.2.2 0 hk
    simp only [Function.iterate_zero_apply,Nat.cast_zero,zero_add,one_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp.2.2 hCPp.le) (by positivity))
  have h1 := p51e3Base_h1 hx hxhalf hw hCH hCPp.le hV.le hsmall
    (by simpa only [abs_of_neg hp.1.2,neg_neg] using B.h1 p.1 hp.1)
    (by simpa only [Function.iterate_zero_apply,Nat.cast_zero,zero_add,one_mul] using hlow 0 hk)
  rw [abs_of_neg hp.1.2] at h1
  have h2 := p51e3Base_h2 hx hx1 hw hCH hsmall (B.h2 p.1 hp.1) hdu
  have h5 : |rE p+p.1/2| ≤ C_P*|p.1|^(w+1) := by
    apply le_of_tendsto ((htr 0 (by omega)).add_const (p.1/2)).abs
    filter_upwards [hevent] with ε hε
    exact (hPre ε hε.1 hε.2.1 p hε.2.2).1
  have h6 : |partialU D rE p+1/2| ≤ C_P*|p.1|^w := by
    apply le_of_tendsto (htUr.add_const (1/2:ℝ)).abs
    filter_upwards [hevent] with ε hε
    exact (hPre ε hε.1 hε.2.1 p hε.2.2).2.1
  refine ⟨twoSided_mono (by linarith) hBCH (abs_nonneg _) h1,
    twoSided_mono (by linarith) hBCH (by positivity) h2,?_,
    h5.trans (by gcongr),h6.trans (by gcongr),?_,?_,?_,?_⟩
  · intro j hj hjk
    by_cases hjtop : j = k
    · subst j
      have hh : |((partialV D)^[k] φE) p| ≤ C_P*|p.1|^((k:ℝ)*w) := by
        apply le_of_tendsto (htφ k le_rfl).abs
        filter_upwards [hevent] with ε hε
        exact hTop ε hε.1 hε.2.1 p hε.2.2
      exact hh.trans (by gcongr)
    · have hh := (p51e3Base_h3 j hx hx1 hw hCH hCPp.le hV.le hsmall
        (B.h3 p.1 hp.1 j hj hjk) (hlow j (by omega))).2
      exact hh.trans (mul_le_mul_of_nonneg_right hBCH (by positivity))
  · have hh : |partialV D rE p-(κ/2)*|p.1|^(w+1)| ≤ C_P*|p.1|^(w+1)*|p.1|^(2-Elem.b0alpha n) := by
      have ht := htr 1 (by omega)
      simp only [Function.iterate_one] at ht
      apply le_of_tendsto (ht.sub_const _).abs
      filter_upwards [hevent] with ε hε
      exact (hPre ε hε.1 hε.2.1 p hε.2.2).2.2.1
    exact hh.trans (by gcongr)
  · intro i hi
    cases i with
    | zero =>
      have hpow : |p.1|^(w+1) ≤ |p.1| := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith : 1 ≤ w+1)
      have hh := abs_add_le (rE p+p.1/2) (-p.1/2)
      have hz : rE p+p.1/2+ -p.1/2 = rE p := by ring
      rw [hz,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
      simp only [Function.iterate_zero_apply,Nat.cast_zero,zero_mul,zero_add,Real.rpow_one]
      have hc : C_P+1/2 ≤ C_B := by dsimp [C_B]; linarith
      nlinarith [mul_le_mul_of_nonneg_left hpow hCPp.le,
        mul_le_mul_of_nonneg_right hc hx.le]
    | succ i =>
      have hh : |((partialV D)^[i+1] rE) p| ≤ C_P*|p.1|^(((i+1:ℕ):ℝ)*w+1) := by
        apply le_of_tendsto (htr (i+1) hi).abs
        filter_upwards [hevent] with ε hε
        by_cases hitop : i+1 = k+1
        · simpa only [hitop,Nat.cast_add,Nat.cast_one] using hRadius ε hε.1 hε.2.1 p hε.2.2
        · exact (hPre ε hε.1 hε.2.1 p hε.2.2).2.2.2.1 (i+1) (by omega) (by omega)
      exact hh.trans (by gcongr)
  · have hh : C_P⁻¹*|p.1|^(w-1) ≤ ΩE p ∧ ΩE p ≤ C_P*|p.1|^(w-1) := by
      constructor
      · apply ge_of_tendsto htΩ
        filter_upwards [hevent] with ε hε
        exact (hPre ε hε.1 hε.2.1 p hε.2.2).2.2.2.2.1.1
      · apply le_of_tendsto htΩ
        filter_upwards [hevent] with ε hε
        exact (hPre ε hε.1 hε.2.1 p hε.2.2).2.2.2.2.1.2
    exact twoSided_mono hCPp hBCP (by positivity) hh
  · intro j hj hjk
    have hh : |((partialV D)^[j] (fun q => Real.log (ΩE q))) p| ≤ C_P*|p.1|^((j:ℝ)*w) := by
      apply le_of_tendsto (htl j hjk).abs
      filter_upwards [hevent] with ε hε
      by_cases hjtop : j = k
      · simpa only [hjtop] using hLapse ε hε.1 hε.2.1 p hε.2.2
      · exact (hPre ε hε.1 hε.2.1 p hε.2.2).2.2.2.2.2 j hj (by omega)
    exact hh.trans (by gcongr)

end CriticalCollapse.ExtOwnerC
