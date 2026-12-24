import C30RSeatEndsThePhysicalWriterOfThePositiveQuadrantOfEveryOriginalRegisteredGaussianArmHasASmoothFourDimensionalInverseInItsOwnFermiRoomWithoutAdjoiningAMissingVertexR3
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "L" => (ModelWithCorners.prod I₂ I₂)
local notation "E" => SpaceTimeModel
variable {M:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C]

/-- The centre inverse yields genuine C¹ inverse readings on a single
neighbourhood.  Combining its first-jet lower rank with genuine all-order
forward regularity at the nearby point (not just at the centre) yields
a full smooth inverse for the very same spacetime event map there. -/
theorem an_actual_four_dimensional_writer_with_an_inverse_first_jet_at_its_center_and_a_genuinely_smooth_open_forward_room_keeps_its_own_smooth_inverse_at_nearby_points
 (F:Ω×C→M)(x:Ω×C)(B:OpenPartialHomeomorph (Ω×C) M)(bx:x∈B.source)(agree:F=ᶠ[𝓝 x] B)
 (inv:ContMDiffAt STModel L ∞ B.symm (F x))(fs:∀ᶠ z in 𝓝 x,ContMDiffAt L STModel ∞ F z):
 ∀ᶠ z in 𝓝 x,∃J:OpenPartialHomeomorph (Ω×C) M,z∈J.source ∧ F=ᶠ[𝓝 z] J ∧
       ContMDiffAt L STModel ∞ F z ∧ ContMDiffAt STModel L ∞ J.symm (F z):=by
 classical
 have fs₀:=fs.self_of_nhds
 have inv₁:ContMDiffAt STModel L 1 B.symm (F x):=inv.of_le (by simp)
 have close:∀ᶠ q in 𝓝 (F x),ContMDiffAt STModel L 1 B.symm q:=(contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp inv₁
 have angle:∀ᶠ z:Ω×C in 𝓝 x,z.2∈(chartAt Ω x.2).source:=continuous_snd.continuousAt.preimage_mem_nhds ((chartAt Ω x.2).open_source.mem_nhds (mem_chart_source _ _))
 filter_upwards [fs,B.open_source.mem_nhds bx,eventually_eventually_nhds.mpr agree,fs₀.continuousAt.tendsto.eventually close,angle] with z smooth bsrc own back ang
 have valz:F z=B z:=own.self_of_nhds
 have bF:B.symm (F z)=z:=valz ▸ B.left_inv bsrc
 obtain ⟨P,ps,pr,nw,pis⟩:=the_two_original_positive_normal_columns_and_the_actual_angular_coordinates_are_smoothly_invertible_in_the_registered_fermi_room x.2 z ang
 let a:E:=P z
 have ps₀:nativeArmNormalCoord x.2 z=a:=pr.self_of_nhds
 have pi:P.symm a=z:=P.left_inv ps
 have atar:a∈P.target:=P.map_source ps
 have psm:ContMDiffAt L STModel ∞ P z:=nw.congr_of_eventuallyEq pr.symm
 have pbs:ContMDiffAt STModel L ∞ P.symm a:=ps₀ ▸ pis
 let X:=F∘P.symm
 let Y:=P∘B.symm
 have xa:X a=F z:=congrArg F pi
 have xreg:ContMDiffAt STModel STModel ∞ X a:=by
   have h:ContMDiffAt L STModel ∞ F (P.symm a):=pi.symm ▸ smooth
   exact h.comp a pbs
 have yreg:ContMDiffAt STModel STModel 1 Y (X a):=by
   rw [xa]
   have h:ContMDiffAt L STModel 1 P (B.symm (F z)):=bF.symm ▸ (psm.of_le (by simp))
   exact h.comp (F z) back
 have piClose:Tendsto P.symm (𝓝 a) (𝓝 z):=pi ▸ pbs.continuousAt.tendsto
 have idg:Y∘X=ᶠ[𝓝 a] id:=by
   filter_upwards [piClose.eventually own,piClose.eventually (B.open_source.mem_nhds bsrc),P.open_target.mem_nhds atar] with u fu hu pu
   change P (B.symm (F (P.symm u)))=u
   rw [fu,B.left_inv hu,P.right_inv pu]
 have jet:=mfderiv_comp (I:=STModel) (I':=STModel) (I'':=STModel) a (yreg.mdifferentiableAt (by simp)) (xreg.mdifferentiableAt (by simp))
 have jId:mfderiv STModel STModel (Y∘X) a=ContinuousLinearMap.id ℝ E:=by
   rw [mfderiv_eq_fderiv,idg.fderiv_eq,fderiv_id]
 have inject:Injective (mfderiv STModel STModel X a):=by
   intro u v uv
   have h:=congrArg (fun T:E→L[ℝ]E=>T u) (jet.symm.trans jId)
   have k:=congrArg (fun T:E→L[ℝ]E=>T v) (jet.symm.trans jId)
   exact h.symm.trans ((congrArg (mfderiv STModel STModel Y (X a)) uv).trans k)
 obtain ⟨K,k₀,kr,xs,ki⟩:=a_full_rank_actual_fermi_coordinate_writer_gives_a_smooth_ambient_inverse_of_the_same_physical_map_at_its_actual_source X a ⟨xreg,inject⟩
 have actualK:X a=K a:=kr.self_of_nhds
 have invK:K.symm (F z)=a:=by rw [←xa,actualK];exact K.left_inv k₀
 refine ⟨P.trans K,⟨ps,k₀⟩,?_,smooth,?_⟩
 · filter_upwards [psm.continuousAt.tendsto.eventually kr,P.open_source.mem_nhds ps] with y hy py
   change F y=K (P y)
   change F (P.symm (P y))=K (P y) at hy
   rw [P.left_inv py] at hy;exact hy
 · have i₁:ContMDiffAt STModel L ∞ P.symm (K.symm (F z)):=invK.symm ▸ pbs
   exact i₁.comp (F z) (xa ▸ ki)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.an_actual_four_dimensional_writer_with_an_inverse_first_jet_at_its_center_and_a_genuinely_smooth_open_forward_room_keeps_its_own_smooth_inverse_at_nearby_points
