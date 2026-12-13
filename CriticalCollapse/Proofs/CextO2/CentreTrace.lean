module

public import CriticalCollapse.Proofs.CextO2.LocalGauge
public import CriticalCollapse.Proofs.CextO2.Closedness
public import CriticalCollapse.Proofs.YClass.Basic

@[expose] public section

namespace CriticalCollapse.CextO2

open Set CentreExt CextO BdBondi DoubleNull
open scoped ENNReal

/-- GT-CT-PERS-L#K2-uniform, value bound
: source cone data and (K) bound phi itself throughout
the lower region by M+aK, independently of every local centre vertex. -/
theorem ctxPers_scalar_value_bound {Λ R a α K M : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hd : YClass.MemY α R d) (hNorm : YClass.yNorm α R d ≤ M)
    {p : ℝ × ℝ} (hp : p ∈ lowerRegion a D) : |φ p| ≤ M+a*K := by
  have hs := hdev.2.2.2.2.2.1
  have hK : 0 ≤ K := (hs.2.2.2.2.2.1 p hp.2.2.2).le.trans (hb.lapseUpper p hp)
  have hseg : ∀ s ∈ Icc 0 p.1, (s,p.2) ∈ lowerRegion a D := by
    intro s hss
    exact ctxPersP1_past hdev hp hss.1 (hss.2.trans hp.2.1) hss.2 le_rfl
  have hm := ctxPersP1_horizontal hp.1 (fun s hss => (hseg s hss).2.2.2)
    (hs.2.2.2.2.1.differentiableOn (by norm_num))
    (fun s hss => by have hh := hb.scalar _ (hseg s hss); linarith [abs_nonneg (partialV D φ (s,p.2))])
  have hpT := hdev.2.1 hp.2.2.2
  have hv : p.2/2 ∈ Icc (0:ℝ) R := ⟨by linarith [hp.1,hp.2.1],by linarith [hpT.2.2]⟩
  have hdata : φ (0,p.2) = d (p.2/2) :=
    (hdev.2.2.2.2.2.2.2.2 (0,p.2) ⟨rfl,by linarith [hp.1,hp.2.1],hpT.2.2⟩).2
  have hval : |φ (0,p.2)| ≤ M := by
    rw [hdata]
    have hh := YClass.abs_le_ckNorm (j := 0) hd.1 (by norm_num) hv
    simp only [iteratedDerivWithin_zero] at hh
    have hY := YClass.ySemi_nonneg (α := α) (ℓ := R) (f := d)
    dsimp [YClass.yNorm] at hNorm
    linarith
  have hfirst : p.1 ≤ a := hp.2.1.trans hp.2.2.1
  calc |φ p| ≤ |φ p-φ (0,p.2)|+|φ (0,p.2)| := by
        simpa only [sub_add_cancel] using abs_add_le (φ p-φ (0,p.2)) (φ (0,p.2))
    _ ≤ K*(p.1-0)+M := add_le_add hm hval
    _ ≤ M+a*K := by nlinarith

/-- GT-CT-PERS-L#K2-uniform, top component bound
(780): the actual topTwo supremum bounds every
second scalar partial at each point of its closed carrier. -/
theorem abs_secondPhi_le_topTwo {S : Set (ℝ × ℝ)} {ω r φ : ℝ × ℝ → ℝ}
    {α C : ℝ} (hC : 0 ≤ C) (hTop : topTwo α S ω r φ ≤ ENNReal.ofReal C)
    {p : ℝ × ℝ} (hp : p ∈ S) (i : Fin 3) : |secondPartials S φ i p| ≤ C := by
  have hi : |secondPartials S φ i p| ≤ maxAbsPartials (secondPartials S φ) p :=
    Finset.le_sup' (fun i => |secondPartials S φ i p|) (Finset.mem_univ i)
  have hn {n : ℕ} (v : Fin (n+1) → (ℝ × ℝ → ℝ)) : 0 ≤ maxAbsPartials v p :=
    (abs_nonneg (v 0 p)).trans (Finset.le_sup' (fun i : Fin (n+1) => |v i p|) (Finset.mem_univ (0 : Fin (n+1))))
  have hpoint : ENNReal.ofReal |secondPartials S φ i p| ≤
      ZClass.supNorm S (fun p => maxAbsPartials (secondPartials S φ) p+
        maxAbsPartials (secondPartials S ω) p+maxAbsPartials (thirdPartials S r) p) := by
    apply le_trans (ENNReal.ofReal_le_ofReal ?_) (le_iSup₂_of_le p hp le_rfl)
    exact (show |secondPartials S φ i p| ≤ maxAbsPartials (secondPartials S φ) p+
      maxAbsPartials (secondPartials S ω) p+maxAbsPartials (thirdPartials S r) p by
        linarith [hn (secondPartials S ω),hn (thirdPartials S r)]).trans (le_abs_self _)
  have hsup : ZClass.supNorm S (fun p => maxAbsPartials (secondPartials S φ) p+
      maxAbsPartials (secondPartials S ω) p+maxAbsPartials (thirdPartials S r) p) ≤ topTwo α S ω r φ :=
    le_self_add.trans (le_self_add.trans le_self_add)
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp ((hpoint.trans hsup).trans hTop)

/-- GT-CT-PERS-L#K2-uniform, trace calculus: a vertical trace of a C2 field has exactly
the source temporal second partial, also at the interval endpoints. -/
theorem secondWithin_verticalTrace {S : Set (ℝ × ℝ)} {I : Set ℝ} {f : ℝ × ℝ → ℝ}
    (hS : UniqueDiffOn ℝ S) (hI : UniqueDiffOn ℝ I) (hf : ContDiffOn ℝ 2 f S)
    (hmap : ∀ t ∈ I, (0,t) ∈ S) {t : ℝ} (ht : t ∈ I) :
    iteratedDerivWithin 2 (fun t => f (0,t)) I t = partialV S (partialV S f) (0,t) := by
  have hline (s : ℝ) : HasDerivWithinAt (fun t : ℝ => ((0,t) : ℝ × ℝ)) (0,1) I s := by
    simpa using ((hasDerivAt_const s 0).prodMk (hasDerivAt_id s)).hasDerivWithinAt
  have hd : ∀ s ∈ I, HasDerivWithinAt (fun t => f (0,t)) (partialV S f (0,s)) I s :=
    fun s hs => (hf.differentiableOn (by norm_num) _ (hmap s hs)).hasFDerivWithinAt.comp_hasDerivWithinAt s (hline s) hmap
  have he : ∀ s ∈ I, derivWithin (fun t => f (0,t)) I s = partialV S f (0,s) :=
    fun s hs => (hd s hs).derivWithin (hI s hs)
  have hpf := (contDiffOn_partialV (n := 1) hf hS).differentiableOn (by norm_num)
  have hdd := (hpf _ (hmap t ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t (hline t) hmap
  simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_zero,partialV] using
    (hdd.congr (fun s hs => he s hs) (he t ht)).derivWithin (hI t ht)

/-- GT-CT-PERS-L#K2-uniform, model centre trace
: its C2 jets on every [c,tau] are controlled by
M+aK, K and topTwo(tau), uniformly as c increases to tau. The remaining
normalizing-gauge conversion is separate from this model-gauge estimate. -/
theorem gtCtPersL_modelCentreTrace_jets {Λ R a α K M τ c C : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hd : YClass.MemY α R d) (hNorm : YClass.yNorm α R d ≤ M)
    (hτ : τ ∈ Ioo 0 a) (hc0 : 0 ≤ c) (hcτ : c < τ) (hC : 0 ≤ C)
    (hTop : topTwo α (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT (fun p => Real.log (Ω p)))
      (pullbackRhoT r) (pullbackRhoT φ) ≤ ENNReal.ofReal C) :
    ContDiffOn ℝ 2 (fun t => φ (t,t)) (Icc c τ) ∧
    ∀ t ∈ Icc c τ,
      |φ (t,t)| ≤ M+a*K ∧
      |derivWithin (fun t => φ (t,t)) (Icc c τ) t| ≤ K ∧
      |iteratedDerivWithin 2 (fun t => φ (t,t)) (Icc c τ) t| ≤ C := by
  have hs := hdev.2.2.2.2.2.1
  have hsub := truncatedTriangle_subset_lowerRegion hdev hfill hτ.2
  have hQD : centreTriangle 0 τ ⊆ D := fun _ hp => (hsub hp).2.2.2
  have hQ := uniqueDiffOn_centreTriangle hτ.1
  let S := rhoTDomain (centreTriangle 0 τ)
  let Φ := pullbackRhoT φ
  have hSc : ContDiffOn ℝ 2 Φ S := contDiffOn_pullbackRhoT (hs.2.2.2.2.1.mono hQD)
  have hmap : ∀ t ∈ Icc c τ, (0,t) ∈ S := fun t ht => by
    change 0 ≤ t-0 ∧ t-0 ≤ t+0 ∧ t+0 ≤ τ
    exact ⟨by linarith [ht.1],by linarith,by linarith [ht.2]⟩
  have he : (fun t => φ (t,t)) = (fun t => Φ (0,t)) := by
    funext t
    simp [Φ,pullbackRhoT,rhoTInv]
  refine ⟨?_,?_⟩
  · rw [he]
    exact hSc.comp (contDiffOn_const.prodMk contDiffOn_id) hmap
  · intro t ht
    have hpL := hsub (show (t,t) ∈ centreTriangle 0 τ from ⟨hc0.trans ht.1,le_rfl,ht.2⟩)
    refine ⟨ctxPers_scalar_value_bound hdev hb hd hNorm hpL,?_,?_⟩
    · have htrace : HasDerivWithinAt (fun t => Φ (0,t)) (partialV S Φ (0,t)) (Icc c τ) t := by
        exact (hSc.differentiableOn (by norm_num) _ (hmap t ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t
          ((hasDerivWithinAt_const t _ 0).prodMk (hasDerivWithinAt_id t _)) hmap
      rw [he,htrace.derivWithin (uniqueDiffOn_Icc hcτ t ht),
        partialV_pullbackRhoT (uniqueDiffOn_rhoTDomain hQ _ (hmap t ht))
          ((hs.2.2.2.2.1.mono hQD).differentiableOn (by norm_num) _ (hmap t ht))]
      simp only [rhoTInv,sub_zero,add_zero]
      rw [Model2.partialU_subset hQD hQ ⟨hc0.trans ht.1,le_rfl,ht.2⟩
        (hs.2.2.2.2.1.differentiableOn (by norm_num) _ hpL.2.2.2),
        Model2.partialV_subset hQD hQ ⟨hc0.trans ht.1,le_rfl,ht.2⟩
        (hs.2.2.2.2.1.differentiableOn (by norm_num) _ hpL.2.2.2)]
      exact (abs_add_le _ _).trans (hb.scalar _ hpL)
    · rw [he,secondWithin_verticalTrace (uniqueDiffOn_rhoTDomain hQ) (uniqueDiffOn_Icc hcτ) hSc hmap ht]
      exact abs_secondPhi_le_topTwo hC hTop (hmap t ht) 2

end CriticalCollapse.CextO2
