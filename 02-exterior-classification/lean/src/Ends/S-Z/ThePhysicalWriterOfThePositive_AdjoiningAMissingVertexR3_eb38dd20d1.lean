import C30RSeatEndsTheActualPhysicalPositiveQuadrantOfAnOrdinaryMissingArmHasAnOpenSpacetimeInverseAtEachMaterialPointInItsRegisteredFermiCoordinatesR2
import C30RSeatEndsTheTruePositiveQuadrantOfACompletedOrdinaryMissingArmHasASmoothPhysicallyTimelikeLogarithmUniformOnAnActualFiniteStripOfItsOriginalAngularLabelsR4
import C30RSeatEndsTheActualObserverNormalizedNormalExponentialOfOneCompactMaterialCornerBodyHasAUniformSignedSquareOfPhysicalFourDimensionalLocalInversesR3
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput WedgeEdge Tod4
noncomputable section
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel

theorem a_full_rank_actual_fermi_coordinate_writer_gives_a_smooth_ambient_inverse_of_the_same_physical_map_at_its_actual_source
 {M:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 (X:E→M)(x:E)(reg:PhysicalRegularAt X x):∃B:OpenPartialHomeomorph E M,x∈B.source ∧ X=ᶠ[𝓝 x] B ∧ ContMDiffAt STModel STModel ∞ X x ∧ ContMDiffAt STModel STModel ∞ B.symm (X x):=by
 classical
 let c:=chartAt E (X x)
 let f:=c∘X
 have cs:X x∈c.source:=mem_chart_source E _
 have cd:ContMDiffAt STModel STModel ∞ c (X x):=(contMDiffOn_chart (I:=STModel) (x:=X x)).contMDiffAt (c.open_source.mem_nhds cs)
 have fD:ContDiffAt ℝ ∞ f x:=contMDiffAt_iff_contDiffAt.mp (cd.comp x reg.1)
 have df:fderiv ℝ f x=mfderiv STModel STModel X x:=by
   have h:=mfderiv_comp (I:=STModel) (I':=STModel) (I'':=STModel) x (cd.mdifferentiableAt (by simp)) (reg.1.mdifferentiableAt (by simp))
   change mfderiv STModel STModel f x=(mfderiv STModel STModel (extChartAt STModel (X x)) (X x)).comp (mfderiv STModel STModel X x) at h
   rw [mfderiv_extChartAt_self] at h
   have h':mfderiv STModel STModel f x=mfderiv STModel STModel X x:=h
   rw [mfderiv_eq_fderiv] at h'
   exact h'
 let D:=fderiv ℝ f x
 have inj:Injective D:=by
   intro u v uv
   apply reg.2
   exact (congrArg (fun Y:E→L[ℝ]E=>Y u) df).symm.trans (uv.trans (congrArg (fun Y:E→L[ℝ]E=>Y v) df))
 have sur:Surjective D:=(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=D.toLinearMap) rfl).mp inj
 let V:E≃L[ℝ]E:=(LinearEquiv.ofBijective D.toLinearMap ⟨inj,sur⟩).toContinuousLinearEquiv
 have pin:HasFDerivAt f V.toContinuousLinearMap x:=(fD.differentiableAt (by simp)).hasFDerivAt
 let A:=fD.toOpenPartialHomeomorph f pin (by simp)
 have ax:x∈A.source:=fD.mem_toOpenPartialHomeomorph_source pin (by simp)
 have inv:ContDiffAt ℝ ∞ A.symm (f x):=fD.to_localInverse pin (by simp)
 refine ⟨A.trans c.symm,⟨ax,c.map_source cs⟩,?_,reg.1,?_⟩
 · filter_upwards [reg.1.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds cs)] with z hz
   exact (c.left_inv hz).symm
 · exact (contMDiffAt_iff_contDiffAt.mpr inv).comp (X x) cd

/-- The native coordinate reader of the same Fermi room keeps BOTH of
its smooth directions and the original (A,B,y) source. -/
theorem the_two_original_positive_normal_columns_and_the_actual_angular_coordinates_are_smoothly_invertible_in_the_registered_fermi_room
 {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold 𝓘(ℝ,Ω) ∞ C]
 (i:C)(z:Ω×C)(h:z.2∈(chartAt Ω i).source):
 let I:=𝓘(ℝ,Ω);let L:=I.prod I;let f:=nativeArmNormalCoord i
 ∃B:OpenPartialHomeomorph (Ω×C) E,z∈B.source ∧ f=ᶠ[𝓝 z] B ∧ ContMDiffAt L STModel ∞ f z ∧ ContMDiffAt STModel L ∞ B.symm (f z):=by
 intro I L f
 let c:=chartAt Ω i
 let D:=(OpenPartialHomeomorph.refl Ω).prod c
 let B:=D.trans nativeArmCoordinatePlanePair.toOpenPartialHomeomorph
 refine ⟨B,⟨⟨trivial,h⟩,trivial⟩,EventuallyEq.rfl,?_,?_⟩
 · have cq:ContMDiffAt I I ∞ c z.2:=(contMDiffOn_chart (I:=I) (x:=i)).contMDiffAt (c.open_source.mem_nhds h)
   have cq':ContMDiffAt L I ∞ (c∘Prod.snd) z:=cq.comp z contMDiffAt_snd
   have out:ContDiff ℝ ∞ (nativeArmCoordinatePlanePair:(Ω×Ω)→E):=by
     change ContDiff ℝ ∞ (fun x:Ω×Ω=> x.1.1 • eAxis 0+x.1.2 • eAxis 1+x.2.1 • eAxis 2+x.2.2 • eAxis 3)
     fun_prop
   have into:ContMDiffAt L 𝓘(ℝ,Ω×Ω) ∞ (fun x:Ω×C=>(x.1,c x.2)) z:=(contMDiffAt_prod_module_iff _).2 ⟨contMDiffAt_fst,cq'⟩
   have o:ContMDiff 𝓘(ℝ,Ω×Ω) STModel ∞ (nativeArmCoordinatePlanePair:(Ω×Ω)→E):=contMDiff_iff_contDiff.mpr out
   let a₀:=fun x:Ω×C=>(x.1,c x.2)
   have ho:ContMDiffAt 𝓘(ℝ,Ω×Ω) STModel ∞ (nativeArmCoordinatePlanePair:(Ω×Ω)→E) (a₀ z):=o.contMDiffAt
   have hm:ContMDiffAt L STModel ∞ ((nativeArmCoordinatePlanePair:(Ω×Ω)→E)∘a₀) z:=ho.comp z into
   have ident:f=((nativeArmCoordinatePlanePair:(Ω×Ω)→E)∘a₀):=rfl
   rw [ident];exact hm
 · obtain ⟨vx,vy,angle⟩:=nativeArmNormalCoord_values i z
   let vals:=fun (x:E)=>(x 2,x 3)
   have pro(k:Fin 4):ContDiff ℝ ∞ (fun x:E=>x k):=(PiLp.proj (𝕜:=ℝ) 2 (fun _:Fin 4=>ℝ) k).contDiff
   have uv:ContMDiff STModel I ∞ (fun x:E=>(x 0,x 1)):=contMDiff_iff_contDiff.mpr ((pro 0).prodMk (pro 1))
   have pv:ContMDiff STModel I ∞ vals:=contMDiff_iff_contDiff.mpr ((pro 2).prodMk (pro 3))
   have q:ContMDiffAt I I ∞ c.symm (vals (f z)):=by
      change ContMDiffAt I I ∞ c.symm ((nativeArmNormalCoord i z) 2,(nativeArmNormalCoord i z) 3)
      rw [angle]
      exact (contMDiffOn_chart_symm (I:=I) (x:=i)).contMDiffAt (c.open_target.mem_nhds (c.map_source h))
   change ContMDiffAt STModel L ∞ (fun x:E=>((x 0,x 1),c.symm (vals x))) (f z)
   have p₀:ContMDiffAt STModel I ∞ (fun x:E=>(x 0,x 1)) (f z):=uv.contMDiffAt
   have p₁:ContMDiffAt STModel I ∞ (c.symm ∘ vals) (f z):=q.comp (f z) pv.contMDiffAt
   exact p₀.prodMk p₁

/-- Apply the original physical-rank test from this very Gaussian room
at every sufficiently near positive point. No event at the missing vertex
is used in forming its spacetime inverse. -/
theorem each_original_registered_gaussian_arm_writes_its_own_positive_quadrant_with_both_smooth_spacetime_directions_at_every_nearby_original_material_point
 {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold 𝓘(ℝ,Ω) ∞ C]
 (H:ClassificationInput (M:=M) (S:=S))(J:ℝ→ℝ×C→M)(κ T:ℝ)(i:C)(D:ActualNativeGaussianFermiWriter H J κ T i):
 let I:=𝓘(ℝ,Ω);let L:=I.prod I
 let X:=actualArmSpacetimeRead J κ i ∘ D.e
 let f:=nativeArmNormalCoord i;let Ψ:=X∘f
 ∀ᶠ z:Ω×C in 𝓝 (0,i),0<z.1.1→0<z.1.2→
   ∃B:OpenPartialHomeomorph (Ω×C) M,z∈B.source ∧ Ψ=ᶠ[𝓝 z] B ∧ ContMDiffAt L STModel ∞ Ψ z ∧ ContMDiffAt STModel L ∞ B.symm (Ψ z):=by
 intro I L X f Ψ
 have ctr:nativeArmNormalCoord i (0,i)∈D.U:=by simpa [nativeArmNormalCoord,nativeArmOriginalCenter] using D.zero
 have near:∀ᶠ z:Ω×C in 𝓝 (0,i),f z∈D.U:=(nativeArmNormalCoord_continuousAt i (0,i) (mem_chart_source Ω i)).preimage_mem_nhds (D.U.isOpen.mem_nhds ctr)
 have chart:∀ᶠ z:Ω×C in 𝓝 (0,i),z.2∈(chartAt Ω i).source:=continuous_snd.continuousAt.preimage_mem_nhds ((chartAt Ω i).open_source.mem_nhds (mem_chart_source Ω i))
 filter_upwards [near,chart] with z native angle
 intro Apos Bpos
 obtain ⟨av,bv,_⟩:=nativeArmNormalCoord_values i z
 have actual:=((D.properties _ native).2.2 (av.symm ▸ Apos) (bv.symm ▸ Bpos)).1
 obtain ⟨B,enter,orig,fs,fb⟩:=the_two_original_positive_normal_columns_and_the_actual_angular_coordinates_are_smoothly_invertible_in_the_registered_fermi_room i z angle
 obtain ⟨K,kin,loc,xs,xb⟩:=a_full_rank_actual_fermi_coordinate_writer_gives_a_smooth_ambient_inverse_of_the_same_physical_map_at_its_actual_source X (f z) actual
 have atz:f z=B z:=orig.self_of_nhds
 have hit:X (f z)=K (f z):=loc.self_of_nhds
 have rev:K.symm (X (f z))=f z:=hit ▸ K.left_inv kin
 refine ⟨B.trans K,⟨enter,(show B z∈K.source from atz ▸ kin)⟩,?_,xs.comp z fs,?_⟩
 · filter_upwards [fs.continuousAt.tendsto.eventually loc,orig] with w hw bw
   exact hw.trans (congrArg K bw)
 · have inv:ContMDiffAt STModel L ∞ B.symm (K.symm (X (f z))):=rev.symm ▸ fb
   exact inv.comp (X (f z)) xb
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_original_registered_gaussian_arm_writes_its_own_positive_quadrant_with_both_smooth_spacetime_directions_at_every_nearby_original_material_point
