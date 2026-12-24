import C30RTod5TheOneTrueNativeShrinkMetricFamilyPaysTheEntireUniformWeightedAngleReserveFromItsPositiveReferenceClockAtTheActualZeroScaleR2

namespace EMClassification.Tod4
open Set Filter Function Matrix Metric ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

private theorem c30rTod5_centered_clock_bank_bounded
    {X Kι : Type*} [TopologicalSpace X] [Fintype Kι]
    (K U : Set X) (Kc : IsCompact K) (KU : K⊆U)
    (f : Kι→X→ℝ) (F : ∀ i,ContinuousOn (f i) U) :
    ∃ a : ℝ,0≤a ∧ ∀ i z,z∈K→|f i z|≤a := by
  classical
  by_cases h : K.Nonempty
  · have t (i : Kι) : ∃ a : ℝ,0≤a ∧ ∀ z∈K,|f i z|≤a := by
      obtain ⟨z,Z,M⟩ := Kc.exists_isMaxOn h ((F i).mono KU).abs
      exact ⟨|f i z|,abs_nonneg _,fun p P=>M P⟩
    choose a a0 A using t
    refine ⟨∑ i,a i,Finset.sum_nonneg (fun i _=>a0 i),?_⟩
    intro i z Z
    exact (A i z Z).trans (Finset.single_le_sum (fun j _=>a0 j) (Finset.mem_univ i))
  · exact ⟨0,le_rfl,fun i p P=>(h ⟨p,P⟩).elim⟩

variable {Z:Type*}[NormedAddCommGroup Z][NormedSpace ℝ Z]

private theorem c30rTod5_centered_clock_joint_fibre_derivative
    (F : (Z×SpaceTimeModel)→ℝ) (U : Set (Z×SpaceTimeModel)) (Uo : IsOpen U)
    (S : ContDiffOn ℝ ∞ F U) (v : SpaceTimeModel) :
    ContDiffOn ℝ ∞
      (fun z : Z×SpaceTimeModel=>normActualOrdinaryPartial (fun x=>F (z.1,x)) v z.2) U := by
  have d := S.fderiv_of_isOpen Uo (m:=∞) (by simp)
  refine (d.clm_apply (contDiffOn_const (c:=((0,v):Z×SpaceTimeModel)))).congr ?_
  intro z hz
  let j : SpaceTimeModel→Z×SpaceTimeModel := fun y=>(z.1,y)
  have J : HasFDerivAt j (ContinuousLinearMap.inr ℝ Z SpaceTimeModel) z.2 :=
    (hasFDerivAt_const (c:=z.1) z.2).prodMk (hasFDerivAt_id z.2)
  have D := ((S.contDiffAt (Uo.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  change fderiv ℝ (F∘j) z.2 v=(fderiv ℝ F z) (0,v)
  exact congrArg (fun A : SpaceTimeModel→L[ℝ]ℝ=>A v) (D.comp z.2 J).fderiv

/-- The compact reserve needed for sharp continuation is bought by
one FIXED comparison graph's true time, including its nonzero second
and third derivatives. The heights of the varying graphs do not
enter the tensor or clock derivatives in this estimate. The original
stationary time itself is not assumed temporal. -/
theorem c30rTod5_one_fixed_actual_temporal_clock_pays_all_original_ambient_jets_even_with_variable_center_of_the_true_receiving_room
    (G : Z→Cov2) (σ : SpaceTimeModel→ℝ) (U K : Set (Z×SpaceTimeModel))
    (Uo : IsOpen U) (Kc : IsCompact K) (KU : K⊆U)
    (gs : ∀ i j,ContDiffOn ℝ ∞ (fun z : Z×SpaceTimeModel=>G z.1 z.2 i j) U)
    (gd : ∀ z∈U,IsUnit (G z.1 z.2).det)
    (sigS : ContDiffOn ℝ ∞ (fun z : Z×SpaceTimeModel=>σ z.2) U)
    (Tem : ∀ z∈U,0<graphActualClockSquare (G z.1) σ z.2) :
    ∃ a b c L : ℝ,0≤a∧0≤b∧0≤c∧0<L ∧
      ∀ z∈K,C30RLead14OriginalWeightedReserve (G z.1) σ z.2 a b c L := by
  let A : Z×SpaceTimeModel→Matrix Ix4 Ix4 ℝ := fun z=>G z.1 z.2
  let q : Z×SpaceTimeModel→ℝ := fun z=>graphActualClockSquare (G z.1) σ z.2
  let cov (i : Ix4) (z : Z×SpaceTimeModel) := graphActualClockCovector σ z.2 i
  let sd (i j : Ix4) (z : Z×SpaceTimeModel) :=
    normActualOrdinaryPartial (fun x=>graphActualClockCovector σ x i) (eAxis j) z.2
  let sdd (i j k : Ix4) (z : Z×SpaceTimeModel) :=
    normActualOrdinaryPartial (fun x=>normActualOrdinaryPartial (fun y=>graphActualClockCovector σ y i)
      (eAxis j) x) (eAxis k) z.2
  have I (i j : Ix4) : ContinuousOn (fun z=>(A z)⁻¹ i j) U :=
    (actualMatrix_inverse_coefficient_contDiffOn U A gs (fun z Z=>(gd z Z).ne_zero) i j).continuousOn
  have d₁ (i j v : Ix4) : ContDiffOn ℝ ∞
      (fun z : Z×SpaceTimeModel=>graphMetricD (G z.1) z.2 (eAxis v) i j) U :=
    c30rTod5_centered_clock_joint_fibre_derivative _ U Uo (gs i j) (eAxis v)
  have d₂ (i j v w : Ix4) : ContDiffOn ℝ ∞
      (fun z : Z×SpaceTimeModel=>graphMetricDD (G z.1) z.2 (eAxis v) (eAxis w) i j) U :=
    c30rTod5_centered_clock_joint_fibre_derivative _ U Uo (d₁ i j v) (eAxis w)
  have cS (i : Ix4) : ContDiffOn ℝ ∞ (cov i) U :=
    c30rTod5_centered_clock_joint_fibre_derivative _ U Uo sigS (eAxis i)
  have sdS (i j : Ix4) : ContDiffOn ℝ ∞ (sd i j) U :=
    c30rTod5_centered_clock_joint_fibre_derivative _ U Uo (cS i) (eAxis j)
  have sddS (i j k : Ix4) : ContDiffOn ℝ ∞ (sdd i j k) U :=
    c30rTod5_centered_clock_joint_fibre_derivative _ U Uo (sdS i j) (eAxis k)
  have qc : ContinuousOn q U := by
    change ContinuousOn (fun z=> -dotProduct (fun i=>cov i z) ((A z)⁻¹ *ᵥ (fun i=>cov i z))) U
    simp only [Matrix.mulVec,dotProduct]
    exact (continuousOn_finset_sum _ (fun i _=>(cS i).continuousOn.mul
      (continuousOn_finset_sum _ (fun j _=>(I i j).mul (cS j).continuousOn)))).neg
  obtain ⟨a0,a0p,V0⟩ := c30rTod5_centered_clock_bank_bounded K U Kc KU
    (fun (k : Ix4×Ix4) z=>A z k.1 k.2) (fun k=>(gs k.1 k.2).continuousOn)
  obtain ⟨a1,a1p,V1⟩ := c30rTod5_centered_clock_bank_bounded K U Kc KU
    (fun (k : Ix4×Ix4×Ix4) z=>graphMetricD (G z.1) z.2 (eAxis k.2.2) k.1 k.2.1)
    (fun k=>(d₁ k.1 k.2.1 k.2.2).continuousOn)
  obtain ⟨a2,a2p,V2⟩ := c30rTod5_centered_clock_bank_bounded K U Kc KU
    (fun (k : Ix4×Ix4×Ix4×Ix4) z=>graphMetricDD (G z.1) z.2 (eAxis k.2.2.1) (eAxis k.2.2.2) k.1 k.2.1)
    (fun k=>(d₂ k.1 k.2.1 k.2.2.1 k.2.2.2).continuousOn)
  obtain ⟨b,bp,VB⟩ := c30rTod5_centered_clock_bank_bounded K U Kc KU
    (fun (k : Ix4×Ix4) z=>(A z)⁻¹ k.1 k.2) (fun k=>I k.1 k.2)
  obtain ⟨c0,c0p,W0⟩ := c30rTod5_centered_clock_bank_bounded K U Kc KU cov (fun i=>(cS i).continuousOn)
  obtain ⟨c1,c1p,W1⟩ := c30rTod5_centered_clock_bank_bounded K U Kc KU
    (fun (k : Ix4×Ix4)=>sd k.1 k.2) (fun k=>(sdS k.1 k.2).continuousOn)
  obtain ⟨c2,c2p,W2⟩ := c30rTod5_centered_clock_bank_bounded K U Kc KU
    (fun (k : Ix4×Ix4×Ix4)=>sdd k.1 k.2.1 k.2.2) (fun k=>(sddS k.1 k.2.1 k.2.2).continuousOn)
  obtain ⟨L,Lp,low⟩ : ∃ L : ℝ,0<L∧∀ z∈K,L≤q z := by
    by_cases H : K.Nonempty
    · obtain ⟨z,Z,M⟩ := Kc.exists_isMinOn H (qc.mono KU)
      exact ⟨q z,Tem z (KU Z),fun x X=>M X⟩
    · exact ⟨1,zero_lt_one,fun x X=>(H ⟨x,X⟩).elim⟩
  refine ⟨a0+a1+a2,b,c0+c1+c2,L,by positivity,bp,by positivity,Lp,?_⟩
  intro z Z
  refine ⟨by positivity,bp,by positivity,Lp,low z Z,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j
    exact (V0 (i,j) z Z).trans (by linarith only [a1p,a2p])
  · exact fun i j=>VB (i,j) z Z
  · intro i v j
    exact (V1 (v,j,i) z Z).trans (by linarith only [a0p,a2p])
  · intro i l v j
    exact (V2 (v,j,i,l) z Z).trans (by linarith only [a0p,a1p])
  · intro i
    exact (W0 i z Z).trans (by linarith only [c1p,c2p])
  · intro i v
    exact (W1 (i,v) z Z).trans (by linarith only [c0p,c2p])
  · intro i v w
    exact (W2 (i,v,w) z Z).trans (by linarith only [c0p,c1p])

/-- The blowup center is still the original horizon angular point.
One radius and one set of derivative and pressure constants work for every
starting angle and every point of the *same* buffered spacetime scale room. -/
theorem c30rTod5_the_actual_rindler_or_harmonic_zoom_pays_uniform_written_angle_reserve_on_one_compact_family_of_original_angular_centers
    (G:(ℝ×Z)→Cov2)(σ:SpaceTimeModel→ℝ)(O:Set ((ℝ×Z)×SpaceTimeModel))(Oo:IsOpen O)
    (K:Set (Z×SpaceTimeModel))(Kc:IsCompact K)
    (kO:∀p∈K,((0,p.1),p.2)∈O)
    (gs:∀i j,ContDiffOn ℝ ∞ (fun q:(ℝ×Z)×SpaceTimeModel=>G q.1 q.2 i j) O)
    (σs:ContDiffOn ℝ ∞ (fun q:(ℝ×Z)×SpaceTimeModel=>σ q.2) O)
    (det₀:∀p∈K,(G (0,p.1) p.2).det≠0)
    (positive:∀p∈K,0<graphActualClockSquare (G (0,p.1)) σ p.2):
    ∃ε₀>0,∃a b C L:ℝ,0≤a ∧ 0≤b ∧ 0≤C ∧ 0<L ∧
      ∀e∈Icc (0:ℝ) ε₀,∀p∈K,((e,p.1),p.2)∈O ∧ IsUnit (G (e,p.1) p.2).det ∧
        C30RLead14OriginalWeightedReserve (G (e,p.1)) σ p.2 a b C L:=by
  let E:=SpaceTimeModel
  let T:=(ℝ×Z)×E
  let m:T→Matrix Ix4 Ix4 ℝ:=fun q=>G q.1 q.2
  let U:=O∩(fun q=> (m q).det) ⁻¹' ({0}:Set ℝ)ᶜ
  have AU:U⊆O:=inter_subset_left
  have detC:ContinuousOn (fun q=>(m q).det) O:=(actualMatrix_det_contDiffOn O m gs).continuousOn
  have Uo:IsOpen U:=detC.isOpen_inter_preimage Oo isClosed_singleton.isOpen_compl
  have nonzero (q:T)(hq:q∈U):(m q).det≠0:=hq.2
  let cov(i:Ix4)(q:T):ℝ:=graphActualClockCovector σ q.2 i
  have DC(i:Ix4):ContinuousOn (cov i) O:=
    (c30rTod5_centered_clock_joint_fibre_derivative _ O Oo σs (eAxis i)).continuousOn
  have inv(i j:Ix4):ContinuousOn (fun z:T=>(m z)⁻¹ i j) U:=
    (actualMatrix_inverse_coefficient_contDiffOn U m (fun i j=>(gs i j).mono AU) nonzero i j).continuousOn
  let q:T→ℝ:=fun y=>graphActualClockSquare (G y.1) σ y.2
  have qC:ContinuousOn q U:=by
    change ContinuousOn (fun y=> -dotProduct (fun i=>cov i y) ((m y)⁻¹ *ᵥ (fun i=>cov i y))) U
    simp only [Matrix.mulVec,dotProduct]
    exact (continuousOn_finsetSum _ (fun i _=>((DC i).mono AU).mul
      (continuousOn_finsetSum _ (fun j _=>(inv i j).mul ((DC j).mono AU))))).neg
  let V:=U∩q⁻¹' Ioi (0:ℝ)
  have Vo:IsOpen V:=qC.isOpen_inter_preimage Uo isOpen_Ioi
  let embed:ℝ×(Z×E)→T:=fun p=>((p.1,p.2.1),p.2.2)
  have em:Continuous embed:=by dsimp only [embed];fun_prop
  let K₀:=embed '' (({0}:Set ℝ)×ˢK)
  have K₀c:IsCompact K₀:=(isCompact_singleton.prod Kc).image em
  have K₀v:K₀⊆V:=by
    rintro _ ⟨⟨e,p⟩,⟨he,hp⟩,rfl⟩
    have e0:e=0:=he
    subst e
    exact ⟨⟨kO p hp,det₀ p hp⟩,positive p hp⟩
  obtain ⟨ε₀,εp,inc⟩:=K₀c.exists_cthickening_subset_open Vo K₀v
  let K₁:=embed '' (Icc (0:ℝ) ε₀×ˢK)
  have K₁c:IsCompact K₁:=(isCompact_Icc.prod Kc).image em
  have K₁v:K₁⊆V:=by
    rintro _ ⟨⟨e,p⟩,⟨he,hp⟩,rfl⟩
    apply inc
    refine mem_cthickening_of_dist_le (embed (e,p)) (embed (0,p)) ε₀ K₀ ⟨(0,p),⟨rfl,hp⟩,rfl⟩ ?_
    change max (max (dist e (0:ℝ)) (dist p.1 p.1)) (dist p.2 p.2)≤ε₀
    have d₁:dist p.1 p.1=0:=dist_self _
    have d₂:dist p.2 p.2=0:=dist_self _
    rw [d₁,d₂,Real.dist_eq,sub_zero,abs_of_nonneg he.1]
    exact max_le (max_le he.2 εp.le) εp.le
  obtain ⟨a,b,C,L,ap,bp,Cp,Lp,all⟩:=
    c30rTod5_one_fixed_actual_temporal_clock_pays_all_original_ambient_jets_even_with_variable_center_of_the_true_receiving_room
      G σ V K₁ Vo K₁c K₁v (fun i j=>(gs i j).mono (fun _ h=>h.1.1))
      (fun z hz=>isUnit_iff_ne_zero.mpr (nonzero z hz.1))
      (σs.mono (fun _ h=>h.1.1)) (fun z hz=>hz.2)
  refine ⟨ε₀,εp,a,b,C,L,ap,bp,Cp,Lp,?_⟩
  intro e he p hp
  have target:((e,p.1),p.2)∈K₁:=⟨(e,p),⟨he,hp⟩,rfl⟩
  exact ⟨(K₁v target).1.1,isUnit_iff_ne_zero.mpr (nonzero _ (K₁v target).1),all _ target⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_rindler_or_harmonic_zoom_pays_uniform_written_angle_reserve_on_one_compact_family_of_original_angular_centers
