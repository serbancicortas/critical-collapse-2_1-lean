module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.SeamJets
public import CriticalCollapse.Proofs.Prio9.BackgroundChart

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 BdFam DoubleNull Gt36

/-- The paper and full background charts give identical comparison
fields at a physical negative-cone point, including the perturbed seam. -/
theorem regionIIEpsilonPart2_backgroundSeam
    {n : ℕ} (hn : 4 ≤ n) {Λ uIn V₀ : ℝ} (huIn : uIn < 0) (hV₀ : 0 < V₀)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ω r φ)
    (hPos : ∀ p ∈ b0P n uIn V₀, 0 < partialV (b0P n uIn V₀) r p)
    {p : ℝ × ℝ} (hp : p ∈ b0D uIn) :
    let Y := b0P n uIn V₀
    let X := b0D uIn
    let O := paperLapse n Ω
    let R := r ∘ toUV n
    let F := φ ∘ toUV n
    (∀ q : KFamily, q.value Y Ω r φ (toUV n p) = q.value X O R F p) ∧
    bondiGammabar Y r (toUV n p) = bondiGammabar X R p ∧
    partialU Y φ (toUV n p) = partialU X F p := by
  intro Y X O R F
  let I := Ico uIn 0
  let g := b0VGamma n
  let gi := Function.invFunOn g I
  let E := toUV n '' X
  have hnt : I.Nontrivial :=
    ⟨uIn,⟨le_rfl,huIn⟩,uIn / 2,⟨by linarith,by linarith⟩,by linarith⟩
  have hGC : ContDiffOn ℝ 4 g I := by
    intro x hx
    exact ((Real.contDiffAt_rpow_const_of_ne (abs_pos.mpr hx.2.ne).ne').comp x
      (contDiffAt_id.abs hx.2.ne)).neg.contDiffWithinAt
  have hGD (x : ℝ) (hx : x ∈ I) : derivWithin g I x = deriv g x :=
    ((CovRootA.centreChartJacobian hn hx.2).2.1.hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Ico uIn 0 x hx)
  have hGpos (x : ℝ) (hx : x ∈ I) : 0 < derivWithin g I x := by
    rw [hGD x hx]
    obtain ⟨hJ,_,hJac⟩ := CovRootA.centreChartJacobian hn hx.2
    change 0 < deriv (b0VGamma n) x
    nlinarith
  have hg := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos
    ordConnected_Ico hnt hGC (by norm_num) hGpos
  have hid : IsIncrDiffeoOn 4 id id I I :=
    ⟨ordConnected_Ico,ordConnected_Ico,hnt,fun _ h => h,fun _ h => h,
      fun _ _ => rfl,fun _ _ => rfl,contDiffOn_id,contDiffOn_id,strictMono_id.strictMonoOn _⟩
  have hX (z : ℝ × ℝ) (hz : z ∈ X) : z ∈ I ×ˢ I :=
    ⟨⟨hz.1,hz.2.1.trans_lt hz.2.2⟩,⟨hz.1.trans hz.2.1,hz.2.2⟩⟩
  have hR : IsNullReparam 4 id id g gi I I I (g '' I) X E := ⟨hid,hg,hX,rfl⟩
  have hId : IsNullReparam 4 id id id id I I I I X X := by
    refine ⟨hid,hid,hX,?_⟩
    simpa only [id_eq, Prod.mk.eta] using (image_id (s := X)).symm
  have hE : E ⊆ Y := by
    change toUV n '' b0D uIn ⊆ b0P n uIn V₀
    rw [toUV_image_b0D (by omega : 1 ≤ n)]
    exact fun z hz => ⟨hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.le.trans hV₀.le⟩
  have hU := uniqueDiffOn_b0D huIn
  have hUE := hR.uniqueDiffOn_image (by norm_num) hU
  obtain ⟨hPaper,hV,_⟩ := Prio9.bn06_backgroundChart hn huIn hV₀ hs
  have hPV (z : ℝ × ℝ) (hz : z ∈ X) : 0 < partialV X R z := by
    change 0 < partialV (b0D uIn) (fun q => r (toUV n q)) z
    rw [hV z hz]
    exact div_pos (hPos _ (hE (mem_image_of_mem _ hz))) (CovRootA.centreChartJacobian hn hz.2.2).1
  have hDerId (x : ℝ) (hx : x ∈ I) : derivWithin id I x = 1 :=
    (hasDerivWithinAt_id _ _).derivWithin (uniqueDiffOn_Ico uIn 0 x hx)
  have hLap (z : ℝ × ℝ) (hz : z ∈ X) : Ω (z.1,g z.2) =
      O z / (derivWithin id I z.1 * derivWithin g I z.2) := by
    rw [hDerId _ (hX z hz).1,one_mul,hGD _ (hX z hz).2]
    change Ω (toUV n z) =
      (Ω (toUV n z) / (2 * (n : ℝ) * |b0VGamma n z.2| ^ (2 * (n : ℝ) - 1))) /
        deriv (b0VGamma n) z.2
    rw [div_div, (CovRootA.centreChartJacobian hn hz.2.2).2.2, div_one]
  have hpE : toUV n p ∈ E := mem_image_of_mem _ hp
  obtain ⟨hf,hb,hν⟩ := regionIIEpsilonPart2_bondiOutgoingGauges (Ω₁ := Ω) (r₁ := r) (φ₁ := φ)
    (Ω₂ := O) (r₂ := R) (φ₂ := F) Subset.rfl Subset.rfl
    hPaper hU hU hPV hR hId (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) hLap
    (fun z hz => by simp only [hDerId _ (hX z hz).1,hDerId _ (hX z hz).2,one_mul,div_one,id_eq,Prod.mk.eta,O])
    hp hp
  obtain ⟨hf',hb',hν'⟩ := regionIIEpsilonPart2_bondiRestriction hs Subset.rfl hE hs.2.1 hUE
    (hE hpE) hpE (hPos _ (hE hpE))
  exact ⟨fun q => (hf' q).trans (hf q),hb'.trans hb,hν'.trans hν⟩

end CriticalCollapse.Cond
