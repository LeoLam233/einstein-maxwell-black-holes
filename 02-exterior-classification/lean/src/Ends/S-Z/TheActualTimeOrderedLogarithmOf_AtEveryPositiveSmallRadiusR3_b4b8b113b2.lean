import C30RSeatEndsThePositiveRadiusAndTheTrueSignedLogarithmicTimeOfTheSameMeasuredMaterialExponentialGiveOneSmoothlyInvertiblePairOfOriginalNormalCoordinatesR4
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "D₂" => (ModelWithCorners.prod I₂ I₂)
local notation "D₁" => (RModel.prod I₂)
local notation "D₀" => (RModel.prod (RModel.prod I₂))
variable {M:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][IsManifold STModel ∞ M]
variable {C X:Type*}[TopologicalSpace C][TopologicalSpace X][ChartedSpace Ω C][ChartedSpace Ω X]
 [IsManifold I₂ ∞ C][IsManifold I₂ ∞ X]

/-- The angular component may move and the normal advance may depend on it.
The receiving angle and the true old radial product are unchanged. -/
theorem the_same_regular_material_two_axis_exponential_over_the_wholly_reached_origin_body_and_its_ordered_normal_clock_give_the_actual_time_zero_spacetime_inverse
 (e:C≃ₜX)(es:ContMDiff I₂ I₂ ∞ e)(eb:ContMDiff I₂ I₂ ∞ e.symm)
 (V:(ℝ×X)≃ₜ(ℝ×X))(vs:ContMDiff D₁ D₁ ∞ V)(vb:ContMDiff D₁ D₁ ∞ V.symm)
 (ξ:ℝ→X→ℝ)(value:∀t x,V (t,x)=(ξ t x,x))
 (w:X→ℝ)(ws:ContMDiff I₂ RModel ∞ w)(F:Ω×X→M)(J:ℝ×ℝ×C→M)
 (room:∀x:X,∀ᶠ z:Ω×X in 𝓝 (0,x),∃B:OpenPartialHomeomorph (Ω×X) M,z∈B.source ∧ F=ᶠ[𝓝 z]B ∧
    ContMDiffAt D₂ STModel ∞ F z ∧ ContMDiffAt STModel D₂ ∞ B.symm (F z))
 (δ:ℝ)(dp:0<δ)(realize:∀r∈Ioo (0:ℝ) δ,∀t y,J (r,t,y)=
   F ((r*Real.exp (ξ t (e y)+w (e y)),r*Real.exp (-(ξ t (e y)+w (e y)))),e y)):
 ∀y:C,∀ᶠ z:ℝ×C in 𝓝 (0,y),0<z.1→let z₀:ℝ×ℝ×C:=(z.1,0,z.2)
   ∃B:OpenPartialHomeomorph (ℝ×ℝ×C) M,z₀∈B.source ∧ J=ᶠ[𝓝 z₀]B ∧ ContMDiffAt D₀ STModel ∞ J z₀ ∧ ContMDiffAt STModel D₀ ∞ B.symm (J z₀):=by
 classical
 let A:ℝ×C≃ₜℝ×X:=(Homeomorph.refl ℝ).prodCongr e
 let G:ℝ×ℝ×C≃ₜℝ×ℝ×X:=(Homeomorph.refl ℝ).prodCongr (A.trans V)
 have aS:ContMDiff D₁ D₁ ∞ A:=contMDiff_fst.prodMk (es.comp contMDiff_snd)
 have aB:ContMDiff D₁ D₁ ∞ A.symm:=contMDiff_fst.prodMk (eb.comp contMDiff_snd)
 have sg:ContMDiff D₀ D₀ ∞ G:=contMDiff_fst.prodMk ((vs.comp aS).comp contMDiff_snd)
 have bg:ContMDiff D₀ D₀ ∞ G.symm:=contMDiff_fst.prodMk ((aB.comp vb).comp contMDiff_snd)
 obtain ⟨T,source,_,tv,_,tS,tB⟩:=the_actual_positive_material_radius_time_and_smooth_angular_normalization_have_one_smooth_inverse_which_reads_the_identical_angle_on_the_full_positive_quadrant (1:ℝ) zero_lt_one w ws
 let B:=G.toOpenPartialHomeomorph.trans T
 have valB(r t:ℝ)(y:C):B (r,t,y)=((r*Real.exp (ξ t (e y)+w (e y)),r*Real.exp (-(ξ t (e y)+w (e y)))),e y):=by
   change T (r,V (t,e y))=_
   rw [value]
   simpa only [one_mul] using tv (r,ξ t (e y),e y)
 have wall:ContMDiff D₀ D₂ ∞ T:=by simpa only [show (fun z:ℝ×ℝ×X=>((z.1*Real.exp (1*z.2.1+w z.2.2),z.1*Real.exp (-(1*z.2.1+w z.2.2))),z.2.2))=T from (funext tv).symm] using tS
 have sB:ContMDiff D₀ D₂ ∞ B:=wall.comp sg
 have srcB(r t:ℝ)(y:C)(hp:0<r):(r,t,y)∈B.source:=⟨mem_univ _,show G (r,t,y)∈T.source from source.symm ▸ hp⟩
 have invB(z:ℝ×ℝ×C)(hz:z∈B.source):ContMDiffAt D₂ D₀ ∞ B.symm (B z):=(bg _).comp _ (tB (T (G z)) (T.map_source hz.2))
 intro y
 let key:=fun z:ℝ×C=>(z.1,(0:ℝ),z.2)
 have keyC:Continuous key:=continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
 have zero:B (key (0,y))=(0,e y):=by rw [show key (0,y)=(0,0,y) from rfl,valB];simp
 have toZero:Tendsto (B∘key) (𝓝 (0,y)) (𝓝 (0,e y)):=by simpa only [Function.comp_apply,zero] using ((sB.continuous.comp keyC).tendsto (0,y))
 have small:∀ᶠ z:ℝ×C in 𝓝 (0,y),z.1<δ:=continuous_fst.continuousAt.eventually (Iio_mem_nhds dp)
 filter_upwards [toZero.eventually (room (e y)),small] with z ok less
 intro pos z₀
 have bs:z₀∈B.source:=srcB _ _ _ pos
 obtain ⟨L,ls,lr,lf,lb⟩:=ok
 have JG:J=ᶠ[𝓝 z₀] F∘B:=by
   have near:∀ᶠ z:ℝ×ℝ×C in 𝓝 z₀,z.1∈Ioo (0:ℝ) δ:=continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds ⟨pos,less⟩)
   filter_upwards [near] with v hv
   exact (realize v.1 hv v.2.1 v.2.2).trans (congrArg F (valB v.1 v.2.1 v.2.2).symm)
 have g:F∘B=ᶠ[𝓝 z₀]L∘B:=(sB z₀).continuousAt.tendsto.eventually lr
 have jj:J z₀=F (B z₀):=JG.self_of_nhds
 have inv:L.symm (F (B z₀))=B z₀:=lr.self_of_nhds.symm ▸ L.left_inv ls
 refine ⟨B.trans L,⟨bs,ls⟩,JG.trans g,(lf.comp z₀ (sB z₀)).congr_of_eventuallyEq JG,?_⟩
 rw [jj]
 have outer:ContMDiffAt D₂ D₀ ∞ B.symm (L.symm (F (B z₀))):=inv.symm ▸ invB z₀ bs
 exact outer.comp _ lb
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_regular_material_two_axis_exponential_over_the_wholly_reached_origin_body_and_its_ordered_normal_clock_give_the_actual_time_zero_spacetime_inverse
