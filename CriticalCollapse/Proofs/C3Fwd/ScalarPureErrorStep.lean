module

public import CriticalCollapse.Proofs.C3Fwd.ScalarHierarchyError
public import CriticalCollapse.Proofs.C3Fwd.HigherPureError
public import CriticalCollapse.Proofs.C3Fwd.WordJetErrors
public import CriticalCollapse.Proofs.Gt36Q.Gluing

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set GtCt14 GtCore148 GGGou2 Gt36Q.Gluing Ode4 Loc4b

/-- Graph node P53G-CONV, scalar pure-u induction step
(P52-GAPS L263–266): lower field/source errors and a bounded classical
reference give the NEXT actual pure-u scalar error. The highest
approximating scalar jet and its bound are derived by the exact scalar
hierarchy and Gronwall, never supplied as hypotheses. -/
theorem p53gConv_scalar_pure_error_step (n : ℕ) (r₀ C : ℝ)
    (hn : 1 ≤ n) (hr₀ : 0 < r₀) (hC : 0 ≤ C) :
    ∃ M ≥ 0, ∀ (k : ℕ) (Λ a b T : ℝ), a < b → 0 < T → n+1 ≤ k →
    ∀ Ω r φ Ω₀ s ψ : ℝ × ℝ → ℝ,
    let D := Icc a b ×ˢ Icc 0 T
    IsDoubleNullSolution k Λ D Ω r φ → IsDoubleNullSolution k Λ D Ω₀ s ψ →
    (∀ p ∈ D, r₀ ≤ r p) → (∀ p ∈ D, r₀ ≤ s p) →
    (∀ u ∈ Icc a b, φ (u,0)=ψ (u,0)) →
    JetDist (n+1) D r (fun _ => 0) C → JetDist (n+1) D s (fun _ => 0) C →
    JetDist n D φ (fun _ => 0) C → JetDist (n+1) D ψ (fun _ => 0) C →
    JetDist n D (bn08PhiSource D s ψ) (fun _ => 0) C →
    ∀ ρ ∈ Icc 0 1,
    JetDist (n+1) D r s (C*ρ) → JetDist n D φ ψ (C*ρ) →
    JetDist (n-1) D (bn08PhiSource D r φ) (bn08PhiSource D s ψ) (C*ρ) →
    ∀ p ∈ D,
      |((partialU D)^[n+1] φ) p-((partialU D)^[n+1] ψ) p| ≤
        (M*T*Real.exp (M*T))*ρ := by
  obtain ⟨M,hM,hnum⟩ := p53gConv_scalar_hierarchy_error n r₀ (2*C) hr₀ (by positivity)
  refine ⟨M,hM,?_⟩
  intro k Λ a b T hab hT hnk Ω r φ Ω₀ s ψ D hs ht hrad hsrad hedge br bs bp bq bF ρ hρ dr dp dF
  have hD := hs.2.1
  let F := bn08PhiSource D r φ
  let G := bn08PhiSource D s ψ
  have hpos : ∀ p ∈ D, 0 < r p := fun p hp => hr₀.trans_le (hrad p hp)
  have hspos : ∀ p ∈ D, 0 < s p := fun p hp => hr₀.trans_le (hsrad p hp)
  have hsrc := gt20_sources hs hpos
  have hsrc₀ := gt20_sources ht hspos
  have cp : ContDiffOn ℝ (n+1:ℕ) φ D := hs.2.2.2.2.1.of_le (by exact_mod_cast hnk)
  have cq : ContDiffOn ℝ (n+1:ℕ) ψ D := ht.2.2.2.2.1.of_le (by exact_mod_cast hnk)
  have cpN : ContDiffOn ℝ (n-1+1:ℕ) φ D := cp.of_le (by norm_cast; omega)
  have cqN : ContDiffOn ℝ (n-1+1:ℕ) ψ D := cq.of_le (by norm_cast; omega)
  have bpN : JetDist (n-1+1) D φ (fun _ => 0) C := by
    simpa only [Nat.sub_add_cancel hn] using bp
  have dpN : JetDist (n-1+1) D φ ψ (C*ρ) := by
    simpa only [Nat.sub_add_cancel hn] using dp
  have cF : ContDiffOn ℝ n F D := hsrc.1.of_le (by exact_mod_cast (show n ≤ k-1 by omega))
  have cG : ContDiffOn ℝ n G D := hsrc₀.1.of_le (by exact_mod_cast (show n ≤ k-1 by omega))
  have heF : EqOn (partialU D (partialV D φ)) F D := hsrc.2.2.2.1
  have heG : EqOn (partialU D (partialV D ψ)) G D := hsrc₀.2.2.2.1
  have bU {N : ℕ} {f : ℝ × ℝ → ℝ} (bf : JetDist N D f (fun _ => 0) C)
      (j : ℕ) (hj : j ≤ N) (p : ℝ × ℝ) (hp : p ∈ D) :
      |((partialU D)^[j] f) p| ≤ C := by
    have hh := gt22_words_of_jetDist (List.replicate j true) bf (by simpa using hj) p hp
    simpa only [gt22_word_replicate,pd,ite_true] using hh
  have dU {N : ℕ} {f g : ℝ × ℝ → ℝ}
      (cf : ContDiffOn ℝ N f D) (cg : ContDiffOn ℝ N g D)
      (df : JetDist N D f g (C*ρ)) (j : ℕ) (hj : j ≤ N)
      (p : ℝ × ℝ) (hp : p ∈ D) :
      |((partialU D)^[j] f) p-((partialU D)^[j] g) p| ≤ C*ρ := by
    have hh := p53gConv_word_error_of_jetDist hD cf cg df
      (List.replicate j true) (by simpa using hj) hp
    simpa only [gt22_word_replicate,pd,ite_true] using hh
  have cr : ContDiffOn ℝ (n+1:ℕ) r D := hs.2.2.2.1.of_le
    (by exact_mod_cast (show n+1 ≤ k+1 by omega))
  have cs : ContDiffOn ℝ (n+1:ℕ) s D := ht.2.2.2.1.of_le
    (by exact_mod_cast (show n+1 ≤ k+1 by omega))
  have hcc : C ≤ 2*C := by linarith
  have hcrho : C*ρ ≤ 2*C*ρ := by nlinarith only [mul_nonneg hC hρ.1]
  have hsourceDiff (i : ℕ) (hi : i < n) (p : ℝ × ℝ) (hp : p ∈ D) :
      |((partialU D)^[i] F) p-((partialU D)^[i] G) p| ≤ C*ρ :=
    dU (cF.of_le (by exact_mod_cast Nat.sub_le n 1))
      (cG.of_le (by exact_mod_cast Nat.sub_le n 1)) dF i (by omega) p hp
  have qeq (f H : ℝ × ℝ → ℝ)
      (he : EqOn (partialU D (partialV D f)) H D)
      (i : ℕ) (hi : 0 < i) (p : ℝ × ℝ) (hp : p ∈ D) :
      ((partialU D)^[i] (partialV D f)) p=((partialU D)^[i-1] H) p := by
    have hh := iterate_partialU_congr (i-1) he hp
    rw [← Function.iterate_succ_apply,show (i-1).succ=i by omega] at hh
    exact hh
  have hnumActual (p : ℝ × ℝ) (hp : p ∈ D) :
      |((partialU D)^[n] F) p-((partialU D)^[n] G) p| ≤
        M*(|((partialU D)^[n+1] φ) p-((partialU D)^[n+1] ψ) p|+ρ) := by
    have hI : (Icc a b).Nontrivial := ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩
    have he := gt20_scalar_hierarchy ordConnected_Icc hI hs hpos hnk hp
    have he₀ := gt20_scalar_hierarchy ordConnected_Icc hI ht hspos hnk hp
    have hh := hnum
      (fun i => ((partialU D)^[i] r) p)
      (fun i => ((partialU D)^[i] (partialU D r)) p)
      (fun i => ((partialU D)^[i] (partialV D r)) p)
      (fun i => ((partialU D)^[i] (partialU D φ)) p)
      (fun i => ((partialU D)^[i] (partialV D φ)) p)
      (fun i => ((partialU D)^[i] F) p)
      (fun i => ((partialU D)^[i] s) p)
      (fun i => ((partialU D)^[i] (partialU D s)) p)
      (fun i => ((partialU D)^[i] (partialV D s)) p)
      (fun i => ((partialU D)^[i] (partialU D ψ)) p)
      (fun i => ((partialU D)^[i] (partialV D ψ)) p)
      (fun i => ((partialU D)^[i] G) p) ρ hρ.1 (hrad p hp)
    have hQB (i : ℕ) (hi : i ≤ n) : |((partialU D)^[i] (partialV D φ)) p| ≤ 2*C := by
      by_cases hz : i=0
      · subst i
        exact (bU (bpN.pd_zero false) 0 (by omega) p hp).trans hcc
      rw [qeq φ F heF i (by omega) p hp]
      have hd := hsourceDiff (i-1) (by omega) p hp
      have hG := bU bF (i-1) (by omega) p hp
      have htri := norm_le_norm_sub_add (((partialU D)^[i-1] F) p) (((partialU D)^[i-1] G) p)
      simp only [Real.norm_eq_abs] at htri
      nlinarith only [hd,hG,htri,mul_le_mul_of_nonneg_left hρ.2 hC]
    have hQD (i : ℕ) (hi : i ≤ n) :
        |((partialU D)^[i] (partialV D φ)) p-((partialU D)^[i] (partialV D ψ)) p| ≤ 2*C*ρ := by
      by_cases hz : i=0
      · subst i
        exact (dU (pd_contDiffOn hD cpN false)
          (pd_contDiffOn hD cqN false)
          (dpN.pd false) 0 (by omega) p hp).trans hcrho
      rw [qeq φ F heF i (by omega) p hp,qeq ψ G heG i (by omega) p hp]
      exact (hsourceDiff (i-1) (by omega) p hp).trans hcrho
    have hb := hh
      (fun i hi => ⟨(bU br i (by omega) p hp).trans hcc,
        (bU (br.pd_zero true) i hi p hp).trans hcc,
        (bU (br.pd_zero false) i hi p hp).trans hcc,hQB i hi⟩)
      (fun i hi => ⟨(bU bs i (by omega) p hp).trans hcc,
        (bU (bs.pd_zero true) i hi p hp).trans hcc,
        (bU (bs.pd_zero false) i hi p hp).trans hcc,
        (bU (bq.pd_zero true) i hi p hp).trans hcc,
        (bU (bq.pd_zero false) i hi p hp).trans hcc,(bU bF i hi p hp).trans hcc⟩)
      (fun i hi => ⟨(dU cr cs dr i (by omega) p hp).trans hcrho,
        (dU (pd_contDiffOn hD cr true) (pd_contDiffOn hD cs true) (dr.pd true) i hi p hp).trans hcrho,
        (dU (pd_contDiffOn hD cr false) (pd_contDiffOn hD cs false) (dr.pd false) i hi p hp).trans hcrho,
        hQD i hi⟩)
      (fun i hi => ⟨(dU (pd_contDiffOn hD cpN true)
        (pd_contDiffOn hD cqN true)
        (dpN.pd true) i (by omega) p hp).trans hcrho,(hsourceDiff i hi p hp).trans hcrho⟩)
      (by simpa only [normalJetProduct] using he)
      (by simpa only [normalJetProduct] using he₀)
    simpa only [← Function.iterate_succ_apply] using hb
  have hbase := p53gConv_mixed_difference_equation hD
    (cp.of_le (by exact_mod_cast (show 2 ≤ n+1 by omega)))
    (cq.of_le (by exact_mod_cast (show 2 ≤ n+1 by omega))) heF heG
  have hfinal := p53gConv_higher_pure_error hn hab hT hM hρ.1 (cp.sub cq) (cF.sub cG) hbase
    (fun u hu => sub_eq_zero.mpr (hedge u hu)) (by
      intro p hp
      rw [p53gConv_u_sub hD n cF cG hp,
        p53gConv_u_sub hD (n+1) cp cq hp]
      exact hnumActual p hp)
  intro p hp
  have hh := hfinal p hp
  rwa [p53gConv_u_sub hD (n+1) cp cq hp] at hh

end CriticalCollapse.C3Fwd
