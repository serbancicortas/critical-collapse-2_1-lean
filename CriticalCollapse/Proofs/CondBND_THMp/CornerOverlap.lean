module

public import CriticalCollapse.Proofs.CondBND_THMp.CornerBounds
public import CriticalCollapse.Proofs.CondBND_THMp.RadiusJets
public import CriticalCollapse.Proofs.BnChainE.CornerTransfer
public import CriticalCollapse.Proofs.FrontierW80.ClosedJetComparison

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter Topology Function Bnc04b Bnc04d BnChainD BnChainE GGGou2 GtCt14

set_option autoImplicit false

/-- The lower-strip jet comparison and the tangential top comparison yield
the ambient order-two comparison above the vertex. The approximants have
already been translated to the reference vertex. -/
theorem bndThmp_upper_corner_of_edge_limits {Λ t w : ℝ}
    {D : Option ℕ → Set (ℝ × ℝ)} {Ω r φ : Option ℕ → ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hw : 0 < w)
    (hfit : ∀ n, bncQuadrant t w ⊆ D n)
    (hs : ∀ n, IsDoubleNullSolution 3 Λ (D n) (Ω n) (r n) (φ n))
    (hv : ∀ n, r n (t,t) = 0 ∧ partialU (D n) (r n) (t,t) = -(1/2:ℝ) ∧
      partialV (D n) (r n) (t,t) = 1/2) :
    let F := fun n => (![r n, fun p => Real.log (Ω n p), φ n] : Fin 3 → ℝ × ℝ → ℝ)
    (∀ j : Fin 3, ∀ δ > 0, ∀ᶠ n in atTop, ∀ u ∈ Icc (t-w) t,
      ‖bnc05Jet (D (some n)) (F (some n) j) (u,t) -
        bnc05Jet (D none) (F none j) (u,t)‖ < δ) →
    (∀ j : Fin 3, ∀ k ≤ 2, TendstoUniformlyOn
      (fun n => iteratedDerivWithin k (fun v => F (some n) j (t,v)) (Icc t (t+w)))
      (iteratedDerivWithin k (fun v => F none j (t,v)) (Icc t (t+w)))
      atTop (Icc t (t+w))) →
    ∃ η ∈ Ioc 0 w, ∀ j : Fin 3, ∀ δ > 0, ∀ᶠ n in atTop, ∀ p ∈ bncQuadrant t η,
      ‖bnc05Jet (D (some n)) (F (some n) j) p - bnc05Jet (D none) (F none j) p‖ < δ := by
  intro F hleft htop
  let Q := bncQuadrant t w
  let T := AxcK3Verified.quadrant w
  let τ := bnc0906Translate t
  let L := Icc 0 w ×ˢ ({0} : Set ℝ)
  let R := ({0} : Set ℝ) ×ˢ Icc 0 w
  have hu := (bnc0904_closed_calculus t hw).1
  have huT := Bnc181.uniqueDiffOn_quadrant hw
  have htmap : MapsTo τ T Q := by
    intro p hp
    change (t-w ≤ t-p.1 ∧ t-p.1 ≤ t) ∧ (t ≤ t+p.2 ∧ t+p.2 ≤ t+w)
    exact ⟨⟨by linarith [hp.1.2],by linarith [hp.1.1]⟩,
      ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩⟩
  have htopmap (v : ℝ) (hp : v ∈ Icc t (t+w)) : (t,v) ∈ Q :=
    ⟨⟨by linarith,le_rfl⟩,hp⟩
  have hsol (n : Option ℕ) : IsDoubleNullSolution 2 Λ Q (Ω n) (r n) (φ n) :=
    Model2.isDoubleNullSolution_mono (GtMisc.gt19_solution_two (hs n)) (hfit n) hu
  have hreg (n : Option ℕ) (j : Fin 3) : ContDiffOn ℝ 2 (F n j) (D n) := by
    fin_cases j
    · exact (hs n).2.2.2.1.of_le (by norm_num)
    · exact ((hs n).2.2.1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).log
        (fun p hp => ((hs n).2.2.2.2.2.1 p hp).ne')
    · exact (hs n).2.2.2.2.1.of_le (by norm_num)
  have hvertex (n : Option ℕ) : r n (t,t) = 0 ∧ partialU Q (r n) (t,t) = -(1/2:ℝ) ∧
      partialV Q (r n) (t,t) = 1/2 := by
    have hp := htopmap t ⟨le_rfl,by linarith⟩
    have hd := (hs n).2.2.2.1.differentiableOn (by norm_num) _ (hfit n hp)
    rw [Model2.partialU_subset (hfit n) hu hp hd,Model2.partialV_subset (hfit n) hu hp hd]
    exact hv n
  have hLsub : L ⊆ T := fun _ hp =>
    ⟨hp.1,(mem_singleton_iff.mp hp.2).symm ▸ (show (0:ℝ) ∈ Icc 0 w from ⟨le_rfl,hw.le⟩)⟩
  have hRsub : R ⊆ T := fun _ hp =>
    ⟨(mem_singleton_iff.mp hp.1).symm ▸ (show (0:ℝ) ∈ Icc 0 w from ⟨le_rfl,hw.le⟩),hp.2⟩
  have Llim (j : Fin 3) (word : List Bool) (hk : word.length ≤ 2) :
      TendstoUniformlyOn (fun n => wordPartial T word (F (some n) j ∘ τ))
        (wordPartial T word (F none j ∘ τ)) atTop L := by
    have hLim : TendstoUniformlyOn (fun n p => wordPartial (D (some n)) word (F (some n) j) (τ p))
        (fun p => wordPartial (D none) word (F none j) (τ p)) atTop L := by
      obtain ⟨k,hk'⟩ := FrontierW80.secondWord_coordinate word hk
      rw [Metric.tendstoUniformlyOn_iff]
      intro δ hδ
      filter_upwards [hleft j δ hδ] with n hn p hp
      have hu' : t-p.1 ∈ Icc (t-w) t := ⟨by linarith [hp.1.2],by linarith [hp.1.1]⟩
      have e : τ p = (t-p.1,t) := by simp [τ,bnc0906Translate,mem_singleton_iff.mp hp.2]
      rw [hk',hk',e]
      exact (dist_le_pi_dist _ _ k).trans_lt (by rw [dist_comm,dist_eq_norm]; exact hn _ hu')
    have hlocal (n : Option ℕ) : ContDiffOn ℝ word.length (F n j) (D n) :=
      (hreg n j).of_le (by exact_mod_cast hk)
    have hm (n : Option ℕ) : MapsTo τ T (D n) := fun _ hp => hfit n (htmap hp)
    exact bnc0906_reflected_edge_words hw hLsub word
      (fun n => (hs (some n)).2.1) (hs none).2.1 (fun n => hm (some n)) (hm none)
      (fun n => hlocal (some n)) (hlocal none) hLim
  have Rlim (j : Fin 3) (k : ℕ) (hk : k ≤ 2) :
      TendstoUniformlyOn (fun n => wordPartial T (List.replicate k false) (F (some n) j ∘ τ))
        (wordPartial T (List.replicate k false) (F none j ∘ τ)) atTop R := by
    have hlen : (List.replicate k false).length ≤ 2 := by simpa using hk
    have hm (n : Option ℕ) : MapsTo τ T (D n) := fun _ hp => hfit n (htmap hp)
    have hreg' (n : Option ℕ) : ContDiffOn ℝ k (F n j) (D n) :=
      (hreg n j).of_le (by exact_mod_cast hk)
    apply bnc0906_reflected_edge_words hw hRsub _
      (fun n => (hs (some n)).2.1) (hs none).2.1 (fun n => hm (some n)) (hm none)
      (fun n => by simpa using hreg' (some n)) (by simpa using hreg' none)
    have hword (n : Option ℕ) (m : ℕ) :
        wordPartial (D n) (List.replicate m false) (F n j) = (partialV (D n))^[m] (F n j) := by
      induction m with
      | zero => rfl
      | succ k ih =>
        rw [List.replicate_succ,Function.iterate_succ_apply']
        change partialV (D n) (wordPartial (D n) (List.replicate k false) (F n j)) = _
        rw [ih]
    have he (n : Option ℕ) (p : ℝ × ℝ) (hp : p ∈ R) :
        wordPartial (D n) (List.replicate k false) (F n j) (τ p) =
          iteratedDerivWithin k (fun v => F n j (t,v)) (Icc t (t+w)) (t+p.2) := by
      have hv : t+p.2 ∈ Icc t (t+w) := ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩
      have hp' : τ p = (t,t+p.2) := by simp [τ,bnc0906Translate,mem_singleton_iff.mp hp.1]
      rw [hword,hp']
      exact (bndThmp_outgoing_trace_jet (by linarith : t < t+w) (hs n).2.1
        (fun _ hx => hfit n (htopmap _ hx)) k (hreg' n) hv).symm
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (htop j k hk) δ hδ] with n hn p hp
    change dist (wordPartial (D none) (List.replicate k false) (F none j) (τ p))
      (wordPartial (D (some n)) (List.replicate k false) (F (some n) j) (τ p)) < δ
    rw [he (some n) p hp,he none p hp]
    exact hn _ ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩
  obtain ⟨η,hη,hr,ho,hφ⟩ := bndThmp_corner_limit_of_edges (c := fun _ => t) hΛ hw hsol hvertex
    (fun w' hw' => ⟨Llim 0 w' hw',Llim 1 w' hw',Llim 2 w' hw'⟩)
    (fun k hk => ⟨Rlim 0 k hk,Rlim 1 k hk,Rlim 2 k hk⟩)
  let S := AxcK3Verified.quadrant η
  let W := bncQuadrant 0 η
  let shift := fun p : ℝ × ℝ => (p.1+t,p.2+t)
  let ρ := bnc0906Translate 0
  have huS := Bnc181.uniqueDiffOn_quadrant hη.1
  have huW := (bnc0904_closed_calculus 0 hη.1).1
  have hρ : MapsTo ρ S W := by
    intro p hp
    change (0-η ≤ 0-p.1 ∧ 0-p.1 ≤ 0) ∧ (0 ≤ 0+p.2 ∧ 0+p.2 ≤ 0+η)
    exact ⟨⟨by linarith [hp.1.2],by linarith [hp.1.1]⟩,
      ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩⟩
  have htS : MapsTo τ S Q := fun _ hp =>
    htmap ⟨⟨hp.1.1,hp.1.2.trans hη.2⟩,hp.2.1,hp.2.2.trans hη.2⟩
  have hm (n : Option ℕ) : MapsTo τ S (D n) := fun _ hp => hfit n (htS hp)
  have hmW (n : Option ℕ) : MapsTo shift W (D n) := by
    intro p hp
    apply hfit n
    change (t-w ≤ p.1+t ∧ p.1+t ≤ t) ∧ (t ≤ p.2+t ∧ p.2+t ≤ t+w)
    exact ⟨⟨by linarith [hp.1.1,hη.2],by linarith [hp.1.2]⟩,
      ⟨by linarith [hp.2.1],by linarith [hp.2.2,hη.2]⟩⟩
  have hc (n : Option ℕ) (j : Fin 3) : ContDiffOn ℝ 2 (F n j ∘ shift) W :=
    (hreg n j).comp (by unfold shift; fun_prop) (hmW n)
  have hnull (j : Fin 3) : UniformJetLimit 2 W
      (fun n => F (some n) j ∘ shift) (F none j ∘ shift) := by
    fin_cases j
    · apply bnc0906_uniformJetLimit_iff_words.mpr
      exact fun word hw' => (bnc0906_uniformJetLimit_iff_words.mp hr) word (hw'.trans (by decide))
    · exact ho
    · exact hφ
  have hshift : shift ∘ ρ = τ := by
    funext p
    exact Prod.ext (by dsimp [shift,ρ,τ,bnc0906Translate]; ring)
      (by dsimp [shift,ρ,τ,bnc0906Translate]; ring)
  refine ⟨η,hη,?_⟩
  intro j δ hδ
  have hl : UniformJetLimit 2 S (fun n => F (some n) j ∘ τ) (F none j ∘ τ) := by
    simp only [← hshift,← Function.comp_assoc]
    apply (bnc0906_translated_jet_limit_iff huS huW (fun _ => huW) hρ (fun _ => hρ)
      (fun n => hc (some n) j) (hc none j)).mpr
    intro word hw'
    exact (((bnc0906_uniformJetLimit_iff_words.mp (hnull j)) word hw').comp ρ).mono hρ
  have hlim := bndNc_reflected_jet_limit huS (hs none).2.1 (fun n => (hs (some n)).2.1)
    (hm none) (fun n => hm (some n)) (fun n => hreg (some n) j) (hreg none j) hl
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim δ hδ] with n hn p hp
  have hp' : (t-p.1,p.2-t) ∈ S :=
    ⟨⟨by linarith [hp.1.2],by linarith [hp.1.1]⟩,⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩⟩
  have e : bnc0906Translate t (t-p.1,p.2-t) = p := Prod.ext (by dsimp [bnc0906Translate]; ring)
    (by dsimp [bnc0906Translate]; ring)
  have h := hn _ hp'
  rwa [e,dist_comm,dist_eq_norm] at h

end CriticalCollapse.Cond
