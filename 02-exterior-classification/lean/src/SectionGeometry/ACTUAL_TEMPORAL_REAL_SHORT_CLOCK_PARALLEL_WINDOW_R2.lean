import TOD4_S1_ACTUAL_TEMPORAL_TRUE_LINEAR_PARALLEL_ARC
import TOD4_S1_ACTUAL_TEMPORAL_EXP_DISPLACED_ORIGINAL_PHASE
import TOD4_S1_ACTUAL_TEMPORAL_UNIT_CLOCK_PERSISTS_WIDENING

open Set Filter Function Metric
open scoped Topology ContDiff
namespace EMClassification.Tod4
noncomputable section

/-- True auxiliary parallel lift on the actual physical short
clock, not an artificial duration-one interval in the base. -/
theorem actualS1_auxiliary_parallel_operator_on_short_physical_clock
    (g : Cov2) (O : Set SpaceTimeModel)
    (hg : RegularWrittenMetric g O) (gs : ∀ y i j,g y i j=g y j i)
    (gsC : ContinuousOn (chartGamma g) O)
    (r : ℝ) (r0 : 0<r) (x v : ℝ→SpaceTimeModel)
    (X : ∀ t∈Icc (0:ℝ) r,x t∈O)
    (xD : ∀ t∈Icc (0:ℝ) r,HasDerivAt x (v t) t)
    (vC : ContinuousOn v (Icc (0:ℝ) r)) :
    ∃ P : ℝ→SpaceTimeModel→L[ℝ]SpaceTimeModel, P 0=ContinuousLinearMap.id ℝ SpaceTimeModel ∧
      (∀ t∈Icc (0:ℝ) r,HasDerivAt P ((-chartGamma g (x t) (v t)).comp (P t)) t) ∧
      ∀ t∈Icc (0:ℝ) r,∀ u w,chartB g (x t) (P t u) (P t w)=chartB g (x 0) u w := by
  let a : ℝ→ℝ := fun s=>r*s
  let b : ℝ→ℝ := fun t=>r⁻¹*t
  have ac (s : ℝ) : HasDerivAt a r s :=
    by simpa only [a,mul_one] using (hasDerivAt_id' s).const_mul r
  have bc (s : ℝ) : HasDerivAt b r⁻¹ s :=
    by simpa only [b,mul_one] using (hasDerivAt_id' s).const_mul r⁻¹
  have ax : MapsTo a (Icc (0:ℝ) 1) (Icc (0:ℝ) r) := by
    intro s S
    exact ⟨mul_nonneg r0.le S.1,by simpa only [a,mul_one] using mul_le_mul_of_nonneg_left S.2 r0.le⟩
  have bx : MapsTo b (Icc (0:ℝ) r) (Icc (0:ℝ) 1) := by
    intro t T
    exact ⟨mul_nonneg (inv_nonneg.mpr r0.le) T.1,by
      simpa only [b,inv_mul_cancel₀ r0.ne'] using mul_le_mul_of_nonneg_left T.2 (inv_nonneg.mpr r0.le)⟩
  have ab (t : ℝ) : a (b t)=t := by dsimp only [a,b]; rw [←mul_assoc,mul_inv_cancel₀ r0.ne',one_mul]
  let c := x∘a
  let d := fun s=>r • v (a s)
  have cd (s : ℝ) (S : s∈Icc (0:ℝ) 1) : HasDerivAt c (d s) s :=
    (xD (a s) (ax S)).scomp s (ac s)
  have vc' : ContinuousOn d (Icc (0:ℝ) 1) :=
    (vC.comp (fun s _=>(ac s).continuousAt.continuousWithinAt) ax).const_smul r
  obtain ⟨P,P0,PD,PE⟩ := actualS1_auxiliary_parallel_operator_preserves_bilinear_form g O hg gs gsC
    c d (fun s S=>X _ (ax S)) cd vc'
  refine ⟨P∘b,by simpa only [Function.comp_apply,b,mul_zero] using P0,?_,?_⟩
  · intro t T
    have Q := (PD (b t) (bx T)).scomp t (bc t)
    change HasDerivAt (P∘b)
      (r⁻¹ • ((-chartGamma g (x (a (b t))) (r • v (a (b t)))).comp (P (b t)))) t at Q
    rw [ab] at Q
    convert Q using 1
    ext u
    simp only [Function.comp_apply,_root_.smul_apply,ContinuousLinearMap.comp_apply,neg_apply,map_smul,←smul_neg]
    rw [smul_smul,inv_mul_cancel₀ r0.ne',one_smul]
  · intro t T u w
    have H := PE (b t) (bx T) u w
    simpa only [c,Function.comp_apply,ab,a,mul_zero] using H

/-- Along the same original short parallel family, compactness of
the tangent support provides one real observation time for all
displaced paths. Every endpoint, including time zero, satisfies
the actual open displaced-velocity condition. -/
theorem actualS1_observation_time_common_for_all_actual_radial_launches
    (x : ℝ→SpaceTimeModel) (P : ℝ→SpaceTimeModel→L[ℝ]SpaceTimeModel)
    (w : SpaceTimeModel) (r : ℝ) (r0 : 0<r)
    (xc : ContinuousOn x (Icc (0:ℝ) r)) (pc : ContinuousOn P (Icc (0:ℝ) r))
    (V : Set SpaceTimeModel) (Vc : IsCompact V)
    (U : Set (GeodesicState×SpaceTimeModel)) (Uo : IsOpen U)
    (H : ∀ u∈V,((x 0,w),P 0 u)∈U) :
    ∃ b>0,b≤r ∧ ∀ t∈Icc (0:ℝ) b,∀ u∈V,((x t,w),P t u)∈U := by
  let T := Icc (0:ℝ) r
  let z : T := ⟨0,le_rfl,r0.le⟩
  let h : T×SpaceTimeModel→GeodesicState×SpaceTimeModel :=
    fun v=>((x v.1,w),P v.1 v.2)
  have Xc : Continuous (fun q : T=>x q) := continuousOn_iff_continuous_domRestrict.mp xc
  have Pc : Continuous (fun q : T=>P q) := continuousOn_iff_continuous_domRestrict.mp pc
  have hc : Continuous h := (((Xc.comp continuous_fst).prodMk continuous_const).prodMk
    ((Pc.comp continuous_fst).clm_apply continuous_snd))
  have K : ({z}:Set T)×ˢV⊆h ⁻¹' U := by
    rintro ⟨t,u⟩ ⟨A,B⟩
    have A' : t=z := mem_singleton_iff.mp A
    subst t
    exact H u B
  obtain ⟨J,W,Jo,_,JZ,VW,JW⟩ :=
    generalized_tube_lemma isCompact_singleton Vc (Uo.preimage hc) K
  obtain ⟨δ,δ0,E⟩ := Metric.mem_nhds_iff.mp (Jo.mem_nhds (JZ (mem_singleton _)))
  let b := min (δ/2) r
  refine ⟨b,lt_min (half_pos δ0) r0,min_le_right _ _,?_⟩
  intro t Tt u U'
  have Tt' : t∈T := ⟨Tt.1,Tt.2.trans (min_le_right _ _)⟩
  have tJ : (⟨t,Tt'⟩ : T)∈J := by
    apply E
    change dist t 0<δ
    rw [Real.dist_eq,sub_zero,abs_of_nonneg Tt.1]
    exact (Tt.2.trans (min_le_left _ _)).trans_lt (half_lt_self δ0)
  have Wz : ((⟨t,Tt'⟩ : T),u)∈J×ˢW := ⟨tJ,VW U'⟩
  exact JW Wz

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_auxiliary_parallel_operator_on_short_physical_clock
#print axioms EMClassification.Tod4.actualS1_observation_time_common_for_all_actual_radial_launches