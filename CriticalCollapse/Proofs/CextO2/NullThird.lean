module

public import CriticalCollapse.Proofs.CextO2.NullSecond

@[expose] public section

namespace CriticalCollapse.CextO2

open Set CentreExt CextO CtxHol Loc4b DoubleNull

/-- Graph node CTX-STRIP, linear derivative bookkeeping
(719): canonical second partials distribute over sums. -/
theorem secondPartials_add {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D) (hg : ContDiffOn ℝ 2 g D)
    (i : Fin 3) {p : ℝ × ℝ} (hp : p ∈ D) :
    secondPartials D (f+g) i p = secondPartials D f i p+secondPartials D g i p := by
  fin_cases i
  · simpa [secondPartials,List.ofFn_succ,pd,Pi.add_apply] using ctxHol_word_add hD 2 hf hg ![true,true] hp
  · simpa [secondPartials,List.ofFn_succ,pd,Pi.add_apply] using ctxHol_word_add hD 2 hf hg ![true,false] hp
  · simpa [secondPartials,List.ofFn_succ,pd,Pi.add_apply] using ctxHol_word_add hD 2 hf hg ![false,false] hp

/-- Graph node CTX-STRIP, linear derivative bookkeeping
(719): canonical second partials distribute over differences. -/
theorem secondPartials_sub {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D) (hg : ContDiffOn ℝ 2 g D)
    (i : Fin 3) {p : ℝ × ℝ} (hp : p ∈ D) :
    secondPartials D (f-g) i p = secondPartials D f i p-secondPartials D g i p := by
  fin_cases i
  · simpa [secondPartials,List.ofFn_succ,pd,Pi.sub_apply] using ctxHol_word_sub hD 2 hf hg ![true,true] hp
  · simpa [secondPartials,List.ofFn_succ,pd,Pi.sub_apply] using ctxHol_word_sub hD 2 hf hg ![true,false] hp
  · simpa [secondPartials,List.ofFn_succ,pd,Pi.sub_apply] using ctxHol_word_sub hD 2 hf hg ![false,false] hp

/-- Graph node CTX-STRIP, third-order coordinate conversion
(675,719): pure null third derivatives are exactly
the binomial inverse combinations of the four tracked rho-t derivatives.
All commutations are proved within the closed carrier at C3 regularity. -/
theorem null_third_pullback_formula {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hint : D ⊆ closure (interior D))
    (hr : ContDiffOn ℝ 3 r D) {p : ℝ × ℝ} (hp : p ∈ D) :
    let S := rhoTDomain D
    let F := pullbackRhoT r
    let q := rhoTMap p
    partialU D (partialU D (partialU D r)) p =
      (-thirdPartials S F 0 q+3*thirdPartials S F 1 q-3*thirdPartials S F 2 q+thirdPartials S F 3 q)/8 ∧
    partialV D (partialV D (partialV D r)) p =
      (thirdPartials S F 0 q+3*thirdPartials S F 1 q+3*thirdPartials S F 2 q+thirdPartials S F 3 q)/8 := by
  dsimp only
  have hq : rhoTMap p ∈ rhoTDomain D := by
    change rhoTInv (rhoTMap p) ∈ D
    rw [rhoTInv_rhoTMap]
    exact hp
  have hru : ContDiffOn ℝ 2 (partialU D r) D := contDiffOn_partialU (n := 2) hr hD
  have hrv : ContDiffOn ℝ 2 (partialV D r) D := contDiffOn_partialV (n := 2) hr hD
  have hm := hrv.sub hru
  have ht := hru.add hrv
  have hbase : EqOn (partialU D (partialV D r)) (partialV D (partialU D r)) D :=
    fun q hq => partialU_partialV_comm (hr.of_le (by norm_num)) hD hq (hint hq)
  have hUVU := DoubleNull.partialU_congr hbase hp
  have hVVU := (partialU_partialV_comm hrv hD hp (hint hp)).trans (DoubleNull.partialV_congr hbase hp)
  have hcm := partialU_partialV_comm hm hD hp (hint hp)
  have hct := partialU_partialV_comm ht hD hp (hint hp)
  have em : EqOn (partialU (rhoTDomain D) (pullbackRhoT r))
      (pullbackRhoT (partialV D r-partialU D r)) (rhoTDomain D) :=
    eqOn_partialU_pullbackRhoT hD (hr.differentiableOn (by norm_num))
  have et : EqOn (partialV (rhoTDomain D) (pullbackRhoT r))
      (pullbackRhoT (partialU D r+partialV D r)) (rhoTDomain D) :=
    eqOn_partialV_pullbackRhoT hD (hr.differentiableOn (by norm_num))
  have e0 := secondPartials_congr em 0 hq
  have e1 := secondPartials_congr et 0 hq
  have e2 := secondPartials_congr et 1 hq
  have e3 := secondPartials_congr et 2 hq
  have h0 := partialU_partialU_pullbackRhoT hD hm hq
  have h1 := partialU_partialU_pullbackRhoT hD ht hq
  have h2 := ctxHol_rho_t_mixed hD ht hq
  have h3 := partialV_partialV_pullbackRhoT hD ht hq
  have m0 := secondPartials_sub hD hrv hru 0 hp
  have m1 := secondPartials_sub hD hrv hru 1 hp
  have m2 := secondPartials_sub hD hrv hru 2 hp
  have t0 := secondPartials_add hD hru hrv 0 hp
  have t1 := secondPartials_add hD hru hrv 1 hp
  have t2 := secondPartials_add hD hru hrv 2 hp
  simp only [rhoTInv_rhoTMap] at h0 h1 h2 h3
  simp [secondPartials] at e0 e1 e2 e3 m0 m1 m2 t0 t1 t2
  simp only [Pi.add_def,Pi.sub_def] at e0 e1 e2 e3 m0 m1 m2 t0 t1 t2
  simp [thirdPartials]
  constructor <;> linarith

/-- Graph node CTX-STRIP, old radius edge conversion
: canonical third-partial pair bounds transfer to
both pure null third derivatives without increasing the real bound. -/
theorem null_third_pair_bound {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hint : D ⊆ closure (interior D))
    (hr : ContDiffOn ℝ 3 r D) {p q : ℝ × ℝ} (hp : p ∈ D) (hq : q ∈ D) {B : ℝ}
    (hB : ∀ i : Fin 4,
      |thirdPartials (rhoTDomain D) (pullbackRhoT r) i (rhoTMap p)-
        thirdPartials (rhoTDomain D) (pullbackRhoT r) i (rhoTMap q)| ≤ B) :
    |partialU D (partialU D (partialU D r)) p-partialU D (partialU D (partialU D r)) q| ≤ B ∧
    |partialV D (partialV D (partialV D r)) p-partialV D (partialV D (partialV D r)) q| ≤ B := by
  obtain ⟨hpu,hpv⟩ := null_third_pullback_formula hD hint hr hp
  obtain ⟨hqu,hqv⟩ := null_third_pullback_formula hD hint hr hq
  have h0 := abs_le.mp (hB 0)
  have h1 := abs_le.mp (hB 1)
  have h2 := abs_le.mp (hB 2)
  have h3 := abs_le.mp (hB 3)
  rw [hpu,hpv,hqu,hqv]
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

end CriticalCollapse.CextO2
