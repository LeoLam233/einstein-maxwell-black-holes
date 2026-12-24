import TOD6_HORIZON_GENERATOR_ACTUAL_STRICT_JET_REPARAM_GERM_R2
open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
/-- A nonzero genuinely read velocity is already a certificate of manifold
differentiability (the total derivative is defined as zero otherwise). -/
theorem horizon_actual_nonzero_read_of_a_physical_curve_pays_its_manifold_differentiability
    (F:ℝ→M) (s:ℝ) (h:(show SpaceTimeModel from mfderiv RModel STModel F s (1:ℝ))≠0):
    MDifferentiableAt RModel STModel F s:=by
  by_contra hn
  apply h
  have hh : mfderiv RModel STModel F s=0:=by simp [mfderiv,hn]
  exact congrArg (fun A:ℝ→L[ℝ]SpaceTimeModel => A 1) hh
/-- Rebase only the physical original clock, with no change of units.
The equality of the true velocity is in the common native tangent model. -/
theorem horizon_actual_own_curve_restart_by_translation_has_identical_physical_velocity_at_different_original_times
    (F G:ℝ→M) (s:ℝ) (h:∀ᶠ u in 𝓝 (0:ℝ),F (s+u)=G u)
    (hg:MDifferentiableAt RModel STModel G 0) :
    MDifferentiableAt RModel STModel F s ∧ (show SpaceTimeModel from velocity F s)=velocity G 0:=by
  let w:=fun t:ℝ => t-s
  have ws:w s=0:=sub_self s
  have dw:HasDerivAt w 1 s:=(hasDerivAt_id' s).sub_const s
  have hW:MDifferentiableAt RModel RModel w s:=mdifferentiableAt_iff_differentiableAt.mpr dw.differentiableAt
  have hG:MDifferentiableAt RModel STModel G (w s):=by rw [ws];exact hg
  have hT:Tendsto w (𝓝 s) (𝓝 (0:ℝ)):=by rw [←ws];exact dw.continuousAt.tendsto
  have hE:F=ᶠ[𝓝 s] G ∘ w:=by
    filter_upwards [hT.eventually h] with t ht
    have h':s+w t=t:=by dsimp only [w];abel
    simpa only [h',comp_apply] using ht
  have hV:(show SpaceTimeModel from velocity F s)=velocity (G ∘ w) s:=
    congrArg (fun A:ℝ→L[ℝ]SpaceTimeModel => A 1) (hE.mfderiv_eq (I:=RModel) (I':=STModel))
  have hReg:=horizon_actual_velocity_reparametrization G w s 1 hG dw
  refine ⟨(hG.comp s hW).congr_of_eventuallyEq hE,?_⟩
  have hReg':(show SpaceTimeModel from velocity (G ∘ w) s)=(1:ℝ) • (show SpaceTimeModel from velocity G (w s)):=hReg
  have heq:(show SpaceTimeModel from velocity G (w s))=velocity G 0:=congrArg (fun t:ℝ => (show SpaceTimeModel from velocity G t)) ws
  exact hV.trans ((hReg'.trans (one_smul ℝ _)).trans heq)
end
end EMClassification
#print axioms EMClassification.horizon_actual_nonzero_read_of_a_physical_curve_pays_its_manifold_differentiability
#print axioms EMClassification.horizon_actual_own_curve_restart_by_translation_has_identical_physical_velocity_at_different_original_times
