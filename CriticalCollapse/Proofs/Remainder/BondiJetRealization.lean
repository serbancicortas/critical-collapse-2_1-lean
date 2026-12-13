module

public import CriticalCollapse.Proofs.Remainder.BondiJetMap
public import CriticalCollapse.Proofs.P66ExtA.MetricRadial
public import CriticalCollapse.Proofs.BondiConv2.Radial

@[expose] public section
namespace CriticalCollapse.Remainder
open Set

/-- EXT-BD2, EXTE-CLOSE §§5.2–5.3: the rational conversion map
is exactly the actual radial jet list on a closed source/image slice.
Only the source Bondi identities are used; second identities are proved
by differentiation within the radial domain. This lemma identifies the
numeric conversion with actual derivatives, including both endpoints. -/
theorem bondiJetMap_realization {I J : Set ℝ} (hI : UniqueDiffOn ℝ I) (hJ : UniqueDiffOn ℝ J)
    {R f Ω Φ γ g N : ℝ → ℝ} {L v : ℝ}
    (hv : v ∈ I) (hmap : MapsTo R I J)
    (hR : ContDiffOn ℝ 2 R I) (hΦ : ContDiffOn ℝ 3 Φ J)
    (hγ : ContDiffOn ℝ 3 γ J) (hg : ContDiffOn ℝ 3 g J)
    (hRv : derivWithin R I v ≠ 0)
    (hpull : EqOn (Φ ∘ R) f I)
    (hγval : γ (R v) = Ω v/derivWithin R I v)
    (hγeq : ∀ ρ ∈ J, derivWithin γ J ρ = γ ρ*ρ*(derivWithin Φ J ρ)^2)
    (hgeq : ∀ ρ ∈ J, derivWithin g J ρ = L*ρ*γ ρ)
    (hNeq : ∀ ρ ∈ J, derivWithin N J ρ =
      (g ρ*derivWithin Φ J ρ/2-N ρ)/(2*ρ)) :
    let y : Fin 8 → ℝ := ![R v,derivWithin R I v,iteratedDerivWithin 2 R I v,
      Ω v,derivWithin f I v,iteratedDerivWithin 2 f I v,N (R v),g (R v)]
    bondiJetMap L y =
      ![γ (R v),derivWithin γ J (R v),iteratedDerivWithin 2 γ J (R v),
        derivWithin g J (R v),iteratedDerivWithin 2 g J (R v),
        derivWithin Φ J (R v),iteratedDerivWithin 2 Φ J (R v),derivWithin N J (R v)] := by
  intro y
  have hφ1 : derivWithin Φ J (R v) = derivWithin f I v/derivWithin R I v := by
    rw [BondiConv2.radialFirst (hΦ.differentiableOn (by norm_num) _ (hmap hv))
      (hR.differentiableOn (by norm_num) _ hv) hmap hRv,
      derivWithin_congr hpull (hpull hv)]
  have hφ2 : iteratedDerivWithin 2 Φ J (R v) =
      iteratedDerivWithin 2 f I v/(derivWithin R I v)^2-
        iteratedDerivWithin 2 R I v*derivWithin f I v/(derivWithin R I v)^3 := by
    rw [BondiConv2.radialSecond ((hΦ _ (hmap hv)).of_le (by norm_num)) (hR _ hv)
      hJ hI hv hmap hRv,iteratedDerivWithin_congr hpull hv,
      derivWithin_congr hpull (hpull hv)]
  have hγ2 := (P66ExtA.bondiGamma_secondThird_identities hJ hγ
    (hΦ.derivWithin hJ (by norm_num)) hγeq (R v) (hmap hv)).1
  have hg2 := (P66ExtA.bondiGammaBar_secondThird_identities hJ hg
    (hγ.of_le (by norm_num)) hgeq (R v) (hmap hv)).1
  have hφsucc : derivWithin (derivWithin Φ J) J (R v) = iteratedDerivWithin 2 Φ J (R v) := by
    rw [show 2 = 1+1 from rfl,iteratedDerivWithin_succ,iteratedDerivWithin_one]
  funext j
  fin_cases j <;> dsimp [bondiJetMap,y]
  · exact hγval.symm
  · rw [hγeq _ (hmap hv),hγval,hφ1]
  · rw [hγ2,hφsucc,hγval,hφ1,hφ2]
    ring
  · rw [hgeq _ (hmap hv),hγval]
  · rw [hg2,hγeq _ (hmap hv),hγval,hφ1]
  · exact hφ1.symm
  · exact hφ2.symm
  · rw [hNeq _ (hmap hv),hφ1]

end CriticalCollapse.Remainder
