import C30RSeatEndsThePhysicalWriterOfThePositiveQuadrantOfEveryOriginalRegisteredGaussianArmHasASmoothFourDimensionalInverseInItsOwnFermiRoomWithoutAdjoiningAMissingVertexR3
import C30RSeatEndsTheOriginalFourDimensionalReadersOfAGenuineArmRemainTheVerySameChosenZeroTimePhysicalExponentialAndAngularRoomsWhenTheComponentIsGluedR2
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge
noncomputable section
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C]

private theorem physical_arm_reweight_smooth (up:Bool)(v:C→ℝ)(vs:ContMDiff I₂ RModel ∞ v)(vp:∀y,0<v y):
 ContMDiff (ModelWithCorners.prod I₂ I₂) (ModelWithCorners.prod I₂ I₂) ∞ (actualOrientedArmNormalPair up v):=by
 let L:=ModelWithCorners.prod I₂ I₂
 have a:ContMDiff L RModel ∞ (fun z:Ω×C=>z.1.1):=(contMDiff_iff_contDiff.mpr (contDiff_fst:ContDiff ℝ ∞ (Prod.fst:Ω→ℝ))).comp contMDiff_fst
 have b:ContMDiff L RModel ∞ (fun z:Ω×C=>z.1.2):=(contMDiff_iff_contDiff.mpr (contDiff_snd:ContDiff ℝ ∞ (Prod.snd:Ω→ℝ))).comp contMDiff_fst
 have h:ContMDiff L RModel ∞ (fun z:Ω×C=>v z.2):=vs.comp contMDiff_snd
 have k:ContMDiff L RModel ∞ (fun z:Ω×C=>(v z.2)⁻¹):=h.inv₀ (fun z=>(vp z.2).ne')
 intro z
 cases up
 · have f:ContMDiffAt L I₂ ∞ (fun w:Ω×C=>(w.1.2*(v w.2)⁻¹,w.1.1*v w.2)) z:=(contMDiffAt_prod_module_iff _).2 ⟨(b.mul k) z,(a.mul h) z⟩
   exact f.prodMk contMDiffAt_snd
 · have f:ContMDiffAt L I₂ ∞ (fun w:Ω×C=>(w.1.1*v w.2,w.1.2*(v w.2)⁻¹)) z:=(contMDiffAt_prod_module_iff _).2 ⟨(a.mul h) z,(b.mul k) z⟩
   exact f.prodMk contMDiffAt_snd

/-- Keep the same arm correction that made the positive four-dimensional
flights coincide on their overlaps. The past arm really interchanges the
two physical coefficients. The inverse undoes precisely that interchange. -/
theorem the_named_corrected_fermi_flight_of_an_original_signed_arm_has_its_true_smooth_spacetime_inverse_on_the_same_positive_quadrant
 (H:ClassificationInput (M:=M) (S:=S))(J:ℝ→ℝ×C→M)(κ T:ℝ)(i:C)(D:ActualNativeGaussianFermiWriter H J κ T i)
 (up:Bool)(v:C→ℝ)(vs:ContMDiff I₂ RModel ∞ v)(vp:∀y,0<v y):
 let X:=actualArmSpacetimeRead J κ i ∘ D.e ∘ nativeArmNormalCoord i
 let Ψ:=X∘actualOrientedArmNormalPair up v
 ∀ᶠ z:Ω×C in 𝓝 (0,i),0<z.1.1→0<z.1.2→
  ∃B:OpenPartialHomeomorph (Ω×C) M,z∈B.source ∧ Ψ=ᶠ[𝓝 z] B ∧
   ContMDiffAt (ModelWithCorners.prod I₂ I₂) STModel ∞ Ψ z ∧ ContMDiffAt STModel (ModelWithCorners.prod I₂ I₂) ∞ B.symm (Ψ z):=by
 classical
 intro X Ψ
 let w:=fun y:C=>if up then (v y)⁻¹ else v y
 have ws:ContMDiff I₂ RModel ∞ w:=by cases up <;> simp only [w,Bool.false_eq_true,if_false,if_true];exact vs;exact vs.inv₀ (fun y=>(vp y).ne')
 have wp(y:C):0<w y:=by cases up <;> simp [w,vp]
 let F:=actualOrientedArmNormalPair up v
 let G:=actualOrientedArmNormalPair up w
 have Fs:=physical_arm_reweight_smooth up v vs vp
 have Gs:=physical_arm_reweight_smooth up w ws wp
 have inv₁(z:Ω×C):G (F z)=z:=by
   rcases z with ⟨⟨A,B⟩,y⟩
   cases up <;> simp [F,G,w,actualOrientedArmNormalPair,mul_assoc,(vp y).ne']
 have inv₂(z:Ω×C):F (G z)=z:=by
   rcases z with ⟨⟨A,B⟩,y⟩
   cases up <;> simp [F,G,w,actualOrientedArmNormalPair,mul_assoc,(vp y).ne']
 let Sx:(Ω×C)≃ₜ(Ω×C):={toFun:=F,invFun:=G,left_inv:=inv₁,right_inv:=inv₂,continuous_toFun:=Fs.continuous,continuous_invFun:=Gs.continuous}
 have z0:F (0,i)=(0,i):=(actualOrientedArmNormalPair_zero_and_continuity up v i (vs i).continuousAt (vp i)).1
 have ft:Tendsto F (𝓝 ((0:Ω),i)) (𝓝 (F (0,i))):=(Fs (0,i)).continuousAt.tendsto
 have trans:Tendsto F (𝓝 (0,i)) (𝓝 (0,i)):=by simpa only [z0] using ft
 filter_upwards [trans.eventually (each_original_registered_gaussian_arm_writes_its_own_positive_quadrant_with_both_smooth_spacetime_directions_at_every_nearby_original_material_point H J κ T i D)] with z hz
 intro a b
 have pos:0<(F z).1.1 ∧ 0<(F z).1.2:=by cases up <;> simp [F,actualOrientedArmNormalPair,mul_pos a (vp _), mul_pos b (inv_pos.mpr (vp _))]
 obtain ⟨K,ent,read,fs,bk⟩:=hz pos.1 pos.2
 let B:=Sx.toOpenPartialHomeomorph.trans K
 refine ⟨B,⟨trivial,ent⟩,(Fs z).continuousAt.tendsto.eventually read,fs.comp z (Fs z),?_⟩
 have back:ContMDiffAt (ModelWithCorners.prod I₂ I₂) (ModelWithCorners.prod I₂ I₂) ∞ G (K.symm (Ψ z)):=Gs _
 exact back.comp (Ψ z) bk
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_named_corrected_fermi_flight_of_an_original_signed_arm_has_its_true_smooth_spacetime_inverse_on_the_same_positive_quadrant
