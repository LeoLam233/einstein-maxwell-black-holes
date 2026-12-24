import C30RSeatEndsOneCompletePhysicalOldGraphGermPaysItsActualSignedMaterialRoomMassForTheCommonStokesTestFromItsOwnFutureSpacetimeFlowAndFrozenReferenceR2
open Set Filter Function MeasureTheory Topology
open scoped Topology Manifold ContDiff BigOperators
namespace EMClassification.C30RSeatEnds
noncomputable section
/-- A compactly contained material chart needs no independent weighted L¹ prices.
The arbitrary measurable localisation on the physical section pulls back on
the true chart and is not assumed continuous or measurable off that room. -/
theorem an_indicator_of_any_Borel_piece_of_the_physical_section_preserves_the_two_true_local_integrability_prices_in_a_compact_material_chart
 {X Y V:Type*}
 [TopologicalSpace X][MeasurableSpace X][BorelSpace X]
 [TopologicalSpace Y][MeasurableSpace Y][BorelSpace Y][T2Space Y]
 [TopologicalSpace V][MeasurableSpace V][BorelSpace V][T2Space V]
 (μ:Measure Y)(ν:Measure V)[IsFiniteMeasureOnCompacts μ][IsFiniteMeasureOnCompacts ν]
 (G:Y→X)(gm:Measurable G)(c:OpenPartialHomeomorph X V)
 (a:OpenPartialHomeomorph Y V)(p:V→Y)(D:V→ℝ)(f:Y→ℝ)
 (U K:Set V)(o:IsOpen U)(small:U⊆K)(comp:IsCompact K)(target:K⊆a.target)
 (ct:U⊆c.target)(pr:∀x∈K,p x=a.symm x)(graph:∀x∈U,G (p x)=c.symm x)
 (dens:ContinuousOn D K)(reg:ContinuousOn f (p '' K))(fm:Measurable f)
 (Z:Set X)(zm:MeasurableSet Z):
 let ψ:=Z.indicator (fun _:X=>(1:ℝ))
 let w:=fun y:Y=>ψ (G y)*f y
 let Γ:=a.source∩a ⁻¹' U
 Measurable w ∧ IntegrableOn w Γ μ ∧
   IntegrableOn (fun x:V=>D x*w (p x)) U ν:=by
  classical
  intro ψ w Γ
  have wm:Measurable w:=(measurable_const.indicator zm |>.comp gm).mul fm
  have cp:ContinuousOn p K:=(a.symm.continuousOn.mono target).congr (fun x hx=>pr x hx)
  have hc:IsCompact (p '' K):=comp.image_of_continuousOn cp
  have sub:Γ⊆p '' K:=by
    intro y hy
    refine ⟨a y,small hy.2,?_⟩
    exact (pr _ (small hy.2)).trans (a.left_inv hy.1)
  have rf:IntegrableOn f Γ μ:=(reg.integrableOn_compact hc).mono_set sub
  have EQ:w=(G ⁻¹' Z).indicator f:=by
    funext y
    by_cases h:G y∈Z <;> simp [w,ψ,Set.indicator, h]
  have ii:IntegrableOn w Γ μ:=by
    rw [EQ]
    exact rf.indicator (gm zm)
  refine ⟨wm,ii,?_⟩
  have eu:ContinuousOn (fun x=>D x*f (p x)) K:=dens.mul (reg.comp cp (mapsTo_image p K))
  have price:IntegrableOn (fun x=>D x*f (p x)) U ν:=(eu.integrableOn_compact comp).mono_set small
  let Uread:U→X:=fun x=>c.symm x.val
  have m:Measurable Uread:=(continuousOn_iff_continuous_restrict.mp (c.symm.continuousOn.mono ct)).measurable
  let VZ := Subtype.val '' (Uread ⁻¹' Z)
  have mZ:MeasurableSet VZ:=(MeasurableEmbedding.subtype_coe o.measurableSet).measurableSet_image' (m zm)
  have agree(x:V):x∈U→((fun z:V=>D z*w (p z)) x=VZ.indicator (fun z=>D z*f (p z)) x) := by
    intro hx
    have id: x∈VZ ↔ G (p x)∈Z:=by
      rw [graph x hx]
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact hy
      · intro hy
        exact ⟨⟨x,hx⟩,hy,rfl⟩
    by_cases h:G (p x)∈Z
    · simp [w,ψ,Set.indicator,h,id.mpr h]
    · have hz:x∉VZ:=fun hh=>h (id.mp hh)
      simp [w,ψ,Set.indicator,h,hz]
  exact (price.indicator mZ).congr_fun (fun x hx=>(agree x hx).symm) o.measurableSet
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.an_indicator_of_any_Borel_piece_of_the_physical_section_preserves_the_two_true_local_integrability_prices_in_a_compact_material_chart
