import C30RSeatEndsTheOpenSetOfAllRealizedCornerOriginsOfAWholeComponentKeepsTheActualFourDimensionalExponentialSmoothlyInvertibleNearItsFullAngularZeroSection
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "L" => (ModelWithCorners.prod I₂ I₂)
variable {M:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C]

/-- The reciprocal angular gauge is not a new physical reference. Its
own smooth inverse rescales the same two initial velocities back over
the unchanged original mark, for both signs at every point of one room. -/
theorem the_angular_gauge_of_one_and_the_same_smooth_material_double_normal_writer_preserves_its_four_dimensional_smooth_local_inverse_on_a_whole_signed_neighbourhood
 (Y:Ω×C→M)(w:C→ℝ)(ws:ContMDiff I₂ RModel ∞ w)(m:C)
 (room:∀ᶠ z:Ω×C in 𝓝 (0,m),∃B:OpenPartialHomeomorph (Ω×C) M,
   z∈B.source ∧ Y=ᶠ[𝓝 z]B ∧ ContMDiffAt L STModel ∞ Y z ∧ ContMDiffAt STModel L ∞ B.symm (Y z)):
 let Z:=fun z:Ω×C=>Y ((z.1.1*Real.exp (-w z.2),z.1.2*Real.exp (w z.2)),z.2)
 ∀ᶠ z:Ω×C in 𝓝 (0,m),∃B:OpenPartialHomeomorph (Ω×C) M,
   z∈B.source ∧ Z=ᶠ[𝓝 z]B ∧ ContMDiffAt L STModel ∞ Z z ∧ ContMDiffAt STModel L ∞ B.symm (Z z):=by
 intro Z
 let norm:ℝ→Ω×C→Ω×C:=fun sign z=>((z.1.1*Real.exp (-sign*w z.2),z.1.2*Real.exp (sign*w z.2)),z.2)
 have smooth(s:ℝ):ContMDiff L L ∞ (norm s):=by
   have proj:ContMDiff L I₂ ∞ (Prod.snd:Ω×C→C):=contMDiff_snd
   have p:ContMDiff L I₂ ∞ (Prod.fst:Ω×C→Ω):=contMDiff_fst
   have one:ContMDiff L RModel ∞ (fun z:Ω×C=>z.1.1):=(contMDiff_iff_contDiff.mpr (contDiff_fst:ContDiff ℝ ∞ (Prod.fst:Ω→ℝ))).comp p
   have two:ContMDiff L RModel ∞ (fun z:Ω×C=>z.1.2):=(contMDiff_iff_contDiff.mpr (contDiff_snd:ContDiff ℝ ∞ (Prod.snd:Ω→ℝ))).comp p
   have e:ContMDiff RModel RModel ∞ Real.exp:=contMDiff_iff_contDiff.mpr Real.contDiff_exp
   have positive:ContMDiff L RModel ∞ (fun z:Ω×C=>Real.exp (s*w z.2)):=e.comp ((contMDiff_const (c:=s)).mul (ws.comp proj))
   have negative:ContMDiff L RModel ∞ (fun z:Ω×C=>Real.exp (-s*w z.2)):=e.comp ((contMDiff_const (c:= -s)).mul (ws.comp proj))
   have first:ContMDiff L I₂ ∞ (fun z:Ω×C=>(z.1.1*Real.exp (-s*w z.2),z.1.2*Real.exp (s*w z.2))):=(contMDiff_prod_module_iff _).2 ⟨one.mul negative,two.mul positive⟩
   exact first.prodMk proj
 have inv(s:ℝ)(z:Ω×C):norm (-s) (norm s z)=z:=by
   obtain ⟨⟨a,b⟩,c⟩:=z
   refine Prod.ext ?_ rfl
   apply Prod.ext
   · change a*Real.exp (-s*w c)*Real.exp (-(-s)*w c)=a
     rw [mul_assoc,←Real.exp_add];simp
   · change b*Real.exp (s*w c)*Real.exp (-s*w c)=b
     rw [mul_assoc,←Real.exp_add];simp
 let H:Homeomorph (Ω×C) (Ω×C) := {
   toFun := norm 1
   invFun := norm (-1)
   left_inv := inv 1
   right_inv := by
     intro z
     change norm 1 (norm (-1) z)=z
     simpa only [neg_neg] using inv (-1) z
   continuous_toFun := (smooth 1).continuous
   continuous_invFun := (smooth (-1)).continuous
 }
 have at0:H (0,m)=(0,m):=by change norm 1 ((0:Ω),m)=((0:Ω),m);simp [norm]
 have eq:Z=Y ∘ H:=by funext z;change Y _=Y (norm 1 z);simp [norm]
 have haveRoom:∀ᶠ z in 𝓝 ((0:Ω),m),∃B:OpenPartialHomeomorph (Ω×C) M,
   H z∈B.source ∧ Y=ᶠ[𝓝 (H z)]B ∧ ContMDiffAt L STModel ∞ Y (H z) ∧ ContMDiffAt STModel L ∞ B.symm (Y (H z)):=by
   have get:Tendsto H (𝓝 ((0:Ω),m)) (𝓝 (H ((0:Ω),m))):=H.continuous.continuousAt.tendsto
   rw [at0] at get
   exact get.eventually room
 filter_upwards [haveRoom] with z rz
 obtain ⟨B,src,ag,dy,db⟩:=rz
 let E:=H.toOpenPartialHomeomorph.trans B
 have atz:Y (H z)=B (H z):=ag.self_of_nhds
 refine ⟨E,⟨Set.mem_univ _,src⟩,?_,?_,?_⟩
 · rw [eq];exact H.continuous.continuousAt.tendsto.eventually ag
 · rw [eq];exact dy.comp z ((smooth 1) z)
 · rw [eq];change ContMDiffAt STModel L ∞ (H.symm∘B.symm) (Y (H z))
   exact ((smooth (-1)) _).comp _ db
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_angular_gauge_of_one_and_the_same_smooth_material_double_normal_writer_preserves_its_four_dimensional_smooth_local_inverse_on_a_whole_signed_neighbourhood
