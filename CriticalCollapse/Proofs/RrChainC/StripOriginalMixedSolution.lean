module

public import CriticalCollapse.Proofs.RrChainC.StripOriginalNegativeChart
public import CriticalCollapse.Proofs.RrChainC.StripMixedChart

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set B0 BnChainA DoubleNull Geom LocRi191

/-- STRIP2-B (Definition 6.1, GT-CONT §2.9). Pull the mixed solution
back on its entire negative portion. The original-coordinate first
strip lies in the part where the change of variables is the identity.
The full negative outgoing cone belongs to the pulled-back domain. -/
theorem strip2B_originalMixedSolution {n : ℕ} (hn : 1 ≤ n)
    {Λ uIn t v vStar V0 : ℝ} (hu : uIn < t) (htv : t < v)
    (hv : v < vStar) (hStar : vStar < 0) (hV0 : 0 ≤ V0)
    {a : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ} :
    let H := bnc01CommonCoordinate n vStar
    let X := H V0
    ∀ (d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X) centerLine a Ωd rd φd),
    let K := H ∘ b0Vchart n
    let F := fun p : ℝ × ℝ => (p.1,K p.2)
    let S := {p : ℝ × ℝ | p.2 ∈ Ico uIn 0 ∧ F p ∈ d.domain}
    let Ω := fun p => d.lapse (F p)*derivWithin K (Ico uIn 0) p.2
    let r := d.radius ∘ F
    let φ := d.scalar ∘ F
    IsDoubleNullSolution 3 Λ S Ω r φ ∧
    (∀ w ∈ Ico t 0, (t,w) ∈ S) ∧
    ∀ p ∈ d.domain, p.2 ≤ v →
      p ∈ S ∧ Ω p = d.lapse p ∧ r p = d.radius p ∧ φ p = d.scalar p := by
  intro H X d K F S Ω r φ
  let Ki := GammaCe.inverseOutgoingChart n ∘ Function.invFunOn H (Icc (b0VGamma n uIn) 0)
  let T := d.domain ∩ {p : ℝ × ℝ | p.2 < H 0}
  have huStar := hu.trans (htv.trans hv)
  have hK : IsIncrDiffeoOn 4 K Ki (Ico uIn 0) (Ico uIn (H 0)) :=
    strip2B_originalNegativeChart hn huStar hStar
  have hUD : UniqueDiffOn ℝ T := d.solution.2.1.inter
    (isOpen_lt continuous_snd continuous_const)
  have hImage : T = F '' S := by
    ext p
    constructor
    · intro hp
      have hpK := d.sub hp.1
      have hp₂ : p.2 ∈ Ico uIn (H 0) :=
        ⟨hpK.1.trans hpK.2.2.1,hp.2⟩
      have he : F (p.1,Ki p.2) = p := Prod.ext rfl (hK.rightInvOn hp₂)
      exact ⟨(p.1,Ki p.2),⟨hK.mapsTo_inv hp₂,by rw [he]; exact hp.1⟩,he⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨hp.2,(hK.mapsTo hp.1).2⟩
  have hReparam : IsNullReparam 4 id id K Ki univ univ (Ico uIn 0) (Ico uIn (H 0)) S T :=
    ⟨⟨ordConnected_univ,ordConnected_univ,nontrivial_univ,
      fun _ _ => mem_univ _,fun _ _ => mem_univ _,fun _ _ => rfl,fun _ _ => rfl,
      contDiffOn_id,contDiffOn_id,strictMono_id.strictMonoOn _⟩,
      hK,fun p hp => ⟨mem_univ _,hp.1⟩,hImage⟩
  have hLapse (p : ℝ × ℝ) (hp : p ∈ S) :
      d.lapse (id p.1,K p.2) = Ω p /
        (derivWithin id univ p.1 * derivWithin K (Ico uIn 0) p.2) := by
    simp [Ω,F,derivWithin_univ,(hK.derivWithin_pos (by decide) hp.1).ne']
  have hSol := (isDoubleNullSolution_reparam_iff hReparam
    (Ω2 := d.lapse) (Ω2b := Ω) (r := d.radius) (rb := r) (φ := d.scalar) (φb := φ)
    (fun _ _ => rfl) (fun _ _ => rfl) hLapse).mp
    (Model2.isDoubleNullSolution_mono d.solution inter_subset_left hUD)
  refine ⟨hSol,?_,?_⟩
  · intro w hw
    have ht0 := (htv.trans hv).trans hStar
    have htI : t ∈ Ico uIn 0 := ⟨hu.le,ht0⟩
    have hwI : w ∈ Ico uIn 0 := ⟨hu.le.trans hw.1,hw.2⟩
    have hKt : K t = t := bnc01_common_centre hn hStar (htv.trans hv).le
    have hLow : t ≤ K w := hKt ▸ hK.strictMonoOn.monotoneOn htI hwI hw.1
    have hTop : K w ≤ X :=
      (bnc01_common_smooth hn hStar).2.1.monotone ((b0Vchart_neg hw.2).le.trans hV0)
    exact ⟨hwI,d.contains (Or.inr ⟨rfl,hLow,hTop⟩)⟩
  · intro p hp hpv
    have hpK := d.sub hp
    have hp₂ : uIn ≤ p.2 := hpK.1.trans hpK.2.2.1
    have hpJ : p.2 ∈ Icc uIn vStar := ⟨hp₂,hpv.trans hv.le⟩
    have hSub : Icc uIn vStar ⊆ Ico uIn 0 := fun w hw => ⟨hw.1,hw.2.trans_lt hStar⟩
    have hId : EqOn K id (Icc uIn vStar) :=
      fun w hw => bnc01_common_centre hn hStar hw.2
    have hF : F p = p := Prod.ext rfl (hId hpJ)
    have hDer : derivWithin K (Ico uIn 0) p.2 = 1 := by
      rw [← derivWithin_subset hSub (uniqueDiffOn_Icc huStar _ hpJ)
        (hK.contDiffOn.differentiableOn (by decide) _ (hSub hpJ)),
        derivWithin_congr hId (hId hpJ)]
      exact (hasDerivWithinAt_id _ _).derivWithin (uniqueDiffOn_Icc huStar _ hpJ)
    refine ⟨⟨hSub hpJ,by rw [hF]; exact hp⟩,?_,congrArg d.radius hF,congrArg d.scalar hF⟩
    change d.lapse (F p)*derivWithin K (Ico uIn 0) p.2 = d.lapse p
    rw [hF,hDer,mul_one]

end CriticalCollapse.RrChainC
