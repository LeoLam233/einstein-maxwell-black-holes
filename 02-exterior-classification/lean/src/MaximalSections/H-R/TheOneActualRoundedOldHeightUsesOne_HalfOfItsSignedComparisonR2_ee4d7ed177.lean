import C30RTod5OneActualFixedEarlyInnerReferenceSphereChoosesBothRoundedProfilesWithUniformLateCutHeightAndTruePowerWeightsR4
import C30RTod5TheTrueOldInnerComparisonUsesItsActualPureClosedActiveAndStrictUnmodifiedRoomsAndTheSameEvenPowerProfileWithoutLosingTheirSeamsR2

namespace EMClassification.Tod4
open Set Function
open scoped ContDiff
noncomputable section
set_option autoImplicit false

/-- The constant term in the exact unrounded formula is read from
the one fixed real reference radius, not refitted at a different
cut or individual sample. Both unchanged and active point readers
can therefore consume the same physical h and its same smooth germ. -/
theorem c30rTod5_the_exact_rounded_reference_height_has_one_common_unrounded_power_and_its_local_smooth_germ_at_every_actual_switch_or_retained_radius
    (κ ε ρ r₀ B:ℝ)(ep:0<ε)(erp:ε<r₀)(E:ε=4*ρ)
    (h:ℝ→ℝ)(smooth:ContDiffOn ℝ ∞ h (Ioo (-2*r₀) (2*r₀)))
    (hread:EqOn h (fun s:ℝ=>if κ=0 then
        B+((ε/4+s)^(-(1/2:ℝ))-r₀^(-(1/2:ℝ)))
        else B+(r₀^(1/2:ℝ)-(ε/4+s)^(1/2:ℝ))) (Ioo (3*ε/16) (2*r₀))):
    let ex:Bool:=if κ=0 then true else false
    let B₁:=if κ=0 then B-r₀^(-(1/2:ℝ)) else B+r₀^(1/2:ℝ)
    EqOn h (fun s:ℝ=>B₁+(if ex then (1:ℝ) else -1)*(ρ+s)^(if ex then -(1/2:ℝ) else 1/2)) (Ioo (3*ε/16) (2*r₀)) ∧
    ∀r∈Icc (ε/2) r₀,r-ρ∈Ioo (3*ε/16) (2*r₀) ∧ ContDiffAt ℝ 2 h (r-ρ):=by
  intro ex B₁
  have eρ:ε/4=ρ:=by linarith only [E]
  have p:0<r₀:=ep.trans erp
  refine ⟨?_,?_⟩
  · intro s hs
    have eq:=hread hs
    by_cases K:κ=0
    · have v:h s=B+((ρ+s)^(-(1/2:ℝ))-r₀^(-(1/2:ℝ))):=by simpa only [K,if_true,eρ] using eq
      change h s=(if κ=0 then B-r₀^(-(1/2:ℝ)) else B+r₀^(1/2:ℝ))+
        (if ex then (1:ℝ) else -1)*(ρ+s)^(if ex then -(1/2:ℝ) else 1/2)
      simp only [ex,K,if_true,one_mul]
      rw [v]
      ring
    · have v:h s=B+(r₀^(1/2:ℝ)-(ρ+s)^(1/2:ℝ)):=by simpa only [K,if_false,eρ] using eq
      change h s=(if κ=0 then B-r₀^(-(1/2:ℝ)) else B+r₀^(1/2:ℝ))+
        (if ex then (1:ℝ) else -1)*(ρ+s)^(if ex then -(1/2:ℝ) else 1/2)
      rw [v]
      simp [ex,K,sub_eq_add_neg] <;> ring
  · intro r hr
    have bounds:r-ρ∈Ioo (3*ε/16) (2*r₀):=⟨by linarith only [hr.1,ep,E],by linarith only [hr.2,ep,p,E]⟩
    have domain:r-ρ∈Ioo (-2*r₀) (2*r₀):=⟨by linarith only [bounds.1,ep,p],bounds.2⟩
    exact ⟨bounds,((smooth.contDiffAt (isOpen_Ioo.mem_nhds domain)).of_le (by simp))⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_exact_rounded_reference_height_has_one_common_unrounded_power_and_its_local_smooth_germ_at_every_actual_switch_or_retained_radius
