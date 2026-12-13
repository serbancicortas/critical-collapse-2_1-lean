module

public import CriticalCollapse.Proofs.Loc4Thm171.Compactness
public import CriticalCollapse.Proofs.Znorm186.H2Limit

@[expose] public section
namespace CriticalCollapse.C3xCont212
open Set Filter Topology Loc4 Loc4b GtCt14 Flat ZClass Loc4Thm171
open scoped ENNReal

/-- Graph node C3-X, compactness step: a uniform positive
Holder modulus and a sup bound on a compact domain give a uniformly convergent
subsequence. No derivative beyond the equi-Holder family is assumed. -/
theorem c3x_compactHolder {D : Set (ℝ × ℝ)} (hc : IsCompact D)
    {β C : ℝ} (hβ : 0 < β) (hC : 0 ≤ C) {fs : ℕ → ℝ × ℝ → ℝ}
    (hcont : ∀ k, ContinuousOn (fs k) D)
    (hb : ∀ k p, p ∈ D → |fs k p| ≤ C)
    (hH : ∀ k, holderSemi β D (fs k) ≤ ENNReal.ofReal C) :
    ∃ (σ : ℕ → ℕ) (f : ℝ × ℝ → ℝ), StrictMono σ ∧ ContinuousOn f D ∧
      TendstoUniformlyOn (fun k => fs (σ k)) f atTop D := by
  have hdiff : ∀ k x, x ∈ D → ∀ y, y ∈ D →
      |fs k y-fs k x| ≤ C*zDist y x^β := by
    intro k x hx y hy
    by_cases he : y = x
    · subst y
      simp only [sub_self,abs_zero]
      exact mul_nonneg hC (Real.rpow_nonneg (zDist_nonneg x x) β)
    have hq : ENNReal.ofReal (|fs k y-fs k x|/zDist y x^β) ≤ ENNReal.ofReal C := by
      apply le_trans _ (hH k)
      unfold holderSemi
      refine le_iSup_of_le y (le_iSup_of_le hy (le_iSup_of_le x (le_iSup_of_le hx ?_)))
      exact le_iSup (fun _ : y ≠ x => ENNReal.ofReal (|fs k y-fs k x|/zDist y x^β)) he
    have hq' : |fs k y-fs k x|/zDist y x^β ≤ C :=
      (ENNReal.ofReal_le_ofReal_iff hC).mp hq
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (zDist_pos he) β)).mp hq'
  apply Ext154.extArzelaAscoli hc fs hcont ⟨C,fun k p hp => by
    simpa only [Real.norm_eq_abs] using hb k p hp⟩
  intro x hx ε hε
  have hz : Continuous (fun y : ℝ × ℝ => zDist y x) := by
    unfold zDist
    fun_prop
  have hh : Continuous (fun y : ℝ × ℝ => C*zDist y x^β) :=
    continuous_const.mul (hz.rpow_const (fun _ => Or.inr hβ.le))
  have hzero : C*zDist x x^β = 0 := by simp [zDist,Real.zero_rpow hβ.ne']
  have hneigh : {y : ℝ × ℝ | C*zDist y x^β < ε} ∈ 𝓝 x :=
    hh.continuousAt.preimage_mem_nhds (gt_mem_nhds (by simpa only [hzero] using hε))
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp hneigh
  refine ⟨d,hd,?_⟩
  intro k y hy hxy
  simpa only [Real.dist_eq] using (hdiff k x hx y hy).trans_lt (hball hxy)

/-- Graph node C3-X, derivative identification:
bounded equi-Holder jets through order n yield a C^n jet limit on the same
closed convex domain, without the extra derivative in LOC4's Lipschitz route. -/
theorem c3x_compactJets {D : Set (ℝ × ℝ)} (hc : IsCompact D) (hv : Convex ℝ D)
    (hu : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D))
    {β C : ℝ} (hβ : 0 < β) (hC : 0 ≤ C) :
    ∀ (n : ℕ) (fs : ℕ → ℝ × ℝ → ℝ),
      (∀ k, ContDiffOn ℝ n (fs k) D) →
      (∀ k, JetDist n D (fs k) (fun _ => 0) C) →
      (∀ k w, w.length ≤ n →
        holderSemi β D (flatWordDerivative D w (fs k)) ≤ ENNReal.ofReal C) →
      ∃ (σ : ℕ → ℕ) (f : ℝ × ℝ → ℝ), StrictMono σ ∧ ContDiffOn ℝ n f D ∧
        UniformJetLimit n D (fun k => fs (σ k)) f := by
  intro n
  induction n with
  | zero =>
    intro fs hfs hb hH
    obtain ⟨σ,f,hσ,hf,hl⟩ := c3x_compactHolder hc hβ hC
      (fun k => (hfs k).continuousOn)
      (fun k p hp => by simpa only [sub_zero] using hb k p hp)
      (fun k => hH k [] (by simp))
    exact ⟨σ,f,hσ,by simpa only [Nat.cast_zero,contDiffOn_zero] using hf,hl⟩
  | succ n ih =>
    intro fs hfs hb hH
    have hHU : ∀ k w, w.length ≤ n →
        holderSemi β D (flatWordDerivative D w (partialU D (fs k))) ≤ ENNReal.ofReal C := by
      intro k w hw
      exact hH k (true::w) (by simpa using Nat.succ_le_succ hw)
    obtain ⟨α,gU,hα,_,hlU⟩ := ih (fun k => partialU D (fs k))
      (fun k => Calc.contDiffOn_partialU hu (hfs k)) (fun k => (hb k).pd_zero true) hHU
    have hHV : ∀ k w, w.length ≤ n →
        holderSemi β D (flatWordDerivative D w (partialV D (fs (α k)))) ≤ ENNReal.ofReal C := by
      intro k w hw
      exact hH (α k) (false::w) (by simpa using Nat.succ_le_succ hw)
    obtain ⟨γ,gV,hγ,_,hlV⟩ := ih (fun k => partialV D (fs (α k)))
      (fun k => Calc.contDiffOn_partialV hu (hfs (α k))) (fun k => (hb (α k)).pd_zero false) hHV
    obtain ⟨δ,g,hδ,_,hl0⟩ := c3x_compactHolder hc hβ hC
      (fun k => (hfs (α (γ k))).continuousOn)
      (fun k p hp => by simpa only [sub_zero] using (hb (α (γ k))).zero p hp)
      (fun k => hH (α (γ k)) [] (by simp))
    have hcauchy : UniformJetCauchy (n+1) D (fun k => fs (α (γ (δ k)))) :=
      ⟨hl0.uniformCauchySeqOn,
        uniformJetLimit_cauchy (uniformJetLimit_subseq hδ (uniformJetLimit_subseq hγ hlU)),
        uniformJetLimit_cauchy (uniformJetLimit_subseq hδ hlV)⟩
    obtain ⟨f,hf,hl⟩ := exists_contDiffOn_uniformJetLimit hv hu hcl (n+1)
      (fun k => fs (α (γ (δ k)))) (fun k => hfs _) hcauchy
    exact ⟨fun k => α (γ (δ k)),f,hα.comp (hγ.comp hδ),hf,hl⟩

/-- Graph node C3-X: a known uniform value limit of
bounded equi-Holder C^n jets is C^n, with a subsequence converging in all
within-domain derivatives through the top order. -/
theorem c3x_fieldLimit {D : Set (ℝ × ℝ)} (hc : IsCompact D) (hv : Convex ℝ D)
    (hu : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D))
    {β C : ℝ} (hβ : 0 < β) (hC : 0 ≤ C) {n : ℕ}
    {fs : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hfs : ∀ k, ContDiffOn ℝ n (fs k) D)
    (hb : ∀ k, JetDist n D (fs k) (fun _ => 0) C)
    (hH : ∀ k w, w.length ≤ n →
      holderSemi β D (flatWordDerivative D w (fs k)) ≤ ENNReal.ofReal C)
    (hl : TendstoUniformlyOn fs f atTop D) :
    ContDiffOn ℝ n f D ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      UniformJetLimit n D (fun k => fs (σ k)) f := by
  obtain ⟨σ,g,hσ,hg,hlg⟩ := c3x_compactJets hc hv hu hcl hβ hC n fs hfs hb hH
  have he : EqOn g f D := by
    intro p hp
    exact tendsto_nhds_unique (hlg.tendsto.tendsto_at hp)
      ((hl.tendsto_at hp).comp hσ.tendsto_atTop)
  exact ⟨hg.congr he.symm,σ,hσ,hlg.congr he⟩

/-- Graph node C3-X: the sum of the three maximum
top-order Z seminorms passes to the C4/C3/C3 jet limit without changing
its constant, including the weighted alpha terms. -/
theorem c3x_zThree_limit {D : Set (ℝ × ℝ)} {α : ℝ} {Xs : ℕ → Triple} {X : Triple}
    {C : ℝ≥0∞}
    (hr : UniformJetLimit 4 D (fun n => (Xs n).1) X.1)
    (hw : UniformJetLimit 3 D (fun n => (Xs n).2.1) X.2.1)
    (hp : UniformJetLimit 3 D (fun n => (Xs n).2.2) X.2.2)
    (hC : ∀ n, ReadyD179.zThree α D (Xs n) ≤ C) :
    ReadyD179.zThree α D X ≤ C := by
  let W : Fin 3 → Type := fun k => Fin (if k = 0 then 4 else 3) → Bool
  let jets := fun (Y : Triple) (k : Fin 3) (w : W k) =>
    flatWordDerivative D (List.ofFn w) (if k = 0 then Y.1 else if k = 1 then Y.2.1 else Y.2.2)
  have hsum (Y : Triple) :
      (∑ k : Fin 3, ⨆ w : W k, zSemi α D (jets Y k w)) = ReadyD179.zThree α D Y := by
    simp [jets,W,ReadyD179.zThree,ReadyD179.zTop,Fin.sum_univ_succ,add_assoc]
  have hconv : ∀ k (w : W k) p, p ∈ D →
      Tendsto (fun n => jets (Xs n) k w p) atTop (𝓝 (jets X k w p)) := by
    intro k w p hp'
    fin_cases k
    · have hj := Znorm186.uniformJetLimit_flatWord (D := D) (List.ofFn w)
        (fs := fun n => (Xs n).1) (f := X.1) (by simpa [W] using hr)
      simpa [jets] using hj.at hp'
    · have hj := Znorm186.uniformJetLimit_flatWord (D := D) (List.ofFn w)
        (fs := fun n => (Xs n).2.1) (f := X.2.1) (by simpa [W] using hw)
      simpa [jets] using hj.at hp'
    · have hj := Znorm186.uniformJetLimit_flatWord (D := D) (List.ofFn w)
        (fs := fun n => (Xs n).2.2) (f := X.2.2) (by simpa [W] using hp)
      simpa [jets] using hj.at hp'
  have hb : ∀ᶠ n in atTop, ∑ k : Fin 3, ⨆ w : W k, zSemi α D (jets (Xs n) k w) ≤ C :=
    Eventually.of_forall fun n => by rw [hsum]; exact hC n
  have hout := Znorm186.zSemi_sum_iSup_le_of_tendstoOn Finset.univ hconv hb
  rwa [hsum] at hout

end CriticalCollapse.C3xCont212
