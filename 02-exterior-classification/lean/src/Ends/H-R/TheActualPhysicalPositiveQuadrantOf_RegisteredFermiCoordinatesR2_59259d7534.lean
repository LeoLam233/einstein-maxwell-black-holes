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

theorem originalMaterialRoomAt_comp {X Y Z:Type*}[TopologicalSpace X][TopologicalSpace Y][TopologicalSpace Z]
 (f:X→Y)(g:Y→Z)(x:X)(a:MaterialRoomAt f x)(b:MaterialRoomAt g (f x)):MaterialRoomAt (g∘f) x:=by
 obtain ⟨F,fx,fe⟩:=a
 obtain ⟨G,gy,ge⟩:=b
 have matchp:f x=F x:=fe.self_of_nhds
 have fc:ContinuousAt f x:=(F.continuousAt fx).congr_of_eventuallyEq fe
 have fg:F x∈G.source:=by rw [←matchp];exact gy
 refine ⟨F.trans G,⟨fx,fg⟩,?_⟩
 filter_upwards [fc.tendsto.eventually ge,fe] with y h e
 exact h.trans (congrArg G e)

theorem originalMaterialRoomAt_congr {X Y:Type*}[TopologicalSpace X][TopologicalSpace Y]
 (f g:X→Y)(x:X)(eq:f=ᶠ[𝓝 x]g)(h:MaterialRoomAt g x):MaterialRoomAt f x:=by
 obtain ⟨e,atx,rep⟩:=h
 exact ⟨e,atx,eq.trans rep⟩

/-- The full-rank condition is tested on the two original tensors' own positive
physical writer. Its physical four-dimensional inverse is made here only at
a real positive point; no spacetime vertex is added to the missing axis. -/
theorem a_smooth_full_rank_written_original_four_coordinate_map_has_its_own_open_spacetime_inverse_at_that_actual_point
 {M:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 (X:E→M)(x:E)(reg:PhysicalRegularAt X x):MaterialRoomAt X x:=by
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
 refine ⟨A.trans c.symm,⟨ax,c.map_source cs⟩,?_⟩
 filter_upwards [reg.1.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds cs)] with z hz
 exact (c.left_inv hz).symm

def nativeArmCoordinatePlanePair : (Ω×Ω)≃ₜE where
 toFun:=fun z=>z.1.1 • eAxis 0+z.1.2 • eAxis 1+z.2.1 • eAxis 2+z.2.2 • eAxis 3
 invFun:=fun w=>((w 0,w 1),(w 2,w 3))
 left_inv:=by intro z;ext <;> simp [eAxis]
 right_inv:=by intro w;ext l;fin_cases l <;> simp [eAxis]
 continuous_toFun:=(((continuous_fst.fst.smul continuous_const).add (continuous_fst.snd.smul continuous_const)).add (continuous_snd.fst.smul continuous_const)).add (continuous_snd.snd.smul continuous_const)
 continuous_invFun:=by
   have e (i:Fin 4):Continuous (fun w:E=>w i):=(PiLp.proj (𝕜:=ℝ) 2 (fun _:Fin 4=>ℝ) i).continuous
   exact ((e 0).prodMk (e 1)).prodMk ((e 2).prodMk (e 3))

theorem nativeArmNormalCoord_own_four_coordinate_room {C:Type*}[TopologicalSpace C][ChartedSpace Ω C]
 (i:C)(z:Ω×C)(h:z.2∈(chartAt Ω i).source):MaterialRoomAt (nativeArmNormalCoord i) z:=by
 let D:=(OpenPartialHomeomorph.refl Ω).prod (chartAt Ω i)
 exact ⟨D.trans nativeArmCoordinatePlanePair.toOpenPartialHomeomorph,⟨⟨trivial,h⟩,trivial⟩,EventuallyEq.rfl⟩

/-- In one and the same registered ordinary Fermi room take a sufficiently
small positive quadrant. Every point of it has an ambient open inverse of the
actual writer, without an extension of the missing origin as a physical event. -/
theorem each_registered_normal_fermi_writer_of_an_original_ordinary_arm_has_an_open_actual_spacetime_inverse_everywhere_on_its_positive_quadrant_near_the_central_angle
 {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold 𝓘(ℝ,Ω) ∞ C]
 (H:ClassificationInput (M:=M) (S:=S))(J:ℝ→ℝ×C→M)(κ T:ℝ)(i:C)(D:ActualNativeGaussianFermiWriter H J κ T i):
 let Ψ:=fun z:Ω×C=>actualArmSpacetimeRead J κ i (D.e (nativeArmNormalCoord i z))
 ∀ᶠ z:Ω×C in 𝓝 (0,i),0<z.1.1→0<z.1.2→MaterialRoomAt Ψ z:=by
 intro Ψ
 have ctr:nativeArmNormalCoord i (0,i)∈D.U:=by
   simpa [nativeArmNormalCoord,nativeArmOriginalCenter] using D.zero
 have near:∀ᶠ z:Ω×C in 𝓝 (0,i),nativeArmNormalCoord i z∈D.U:=(nativeArmNormalCoord_continuousAt i (0,i) (mem_chart_source Ω i)).preimage_mem_nhds (D.U.isOpen.mem_nhds ctr)
 have chart:∀ᶠ z:Ω×C in 𝓝 (0,i),z.2∈(chartAt Ω i).source:=continuous_snd.continuousAt.preimage_mem_nhds ((chartAt Ω i).open_source.mem_nhds (mem_chart_source Ω i))
 filter_upwards [near,chart] with z native angle
 intro p q
 obtain ⟨a,b,_⟩:=nativeArmNormalCoord_values i z
 have actual:=((D.properties _ native).2.2 (a.symm ▸ p) (b.symm ▸ q)).1
 exact originalMaterialRoomAt_comp (nativeArmNormalCoord i) (actualArmSpacetimeRead J κ i∘D.e) z (nativeArmNormalCoord_own_four_coordinate_room i z angle) (a_smooth_full_rank_written_original_four_coordinate_map_has_its_own_open_spacetime_inverse_at_that_actual_point _ _ actual)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.each_registered_normal_fermi_writer_of_an_original_ordinary_arm_has_an_open_actual_spacetime_inverse_everywhere_on_its_positive_quadrant_near_the_central_angle
