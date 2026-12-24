import C30RTod5TheActualCompactClockZeroAngleHasOneFiniteChoiceOfCompactReceivingSubroomsAndOneWidthForItsOwnPhysicalConditions
namespace EMClassification.C30RSeatEnds
open Set Function Topology Tod4
open scoped Topology BigOperators
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)

/-- The finite receivers are inside both the measured writer and the original physical
terminal chart. The widths and curvature and jet constants are uniform on this very
cover; the concrete pointwise receipts keep their own (possibly better) bounds. -/
theorem the_same_compact_angular_body_has_one_finite_real_receiving_cover_one_late_cut_and_joint_bounds_for_the_actual_power_pressure_and_full_first_jet
 {C:Type*}[TopologicalSpace C][CompactSpace C]
 (a:C→OpenPartialHomeomorph C Ω)(live:∀i,i∈(a i).source)
 (other:C→Set C)(openOther:∀i,IsOpen (other i))(otherLive:∀i,i∈other i)
 (room:C→Set Ω)(op:∀i,IsOpen (room i))(self:∀i,a i i∈room i)
 (P J:C→Set Ω→ℝ→ℝ→Prop)
 (loc:∀i:C,∀U:Set Ω,IsCompact U→U⊆room i→
     (∃r>0,∃m>0,P i U r m) ∧ (∃r>0,∃b≥0,J i U r b)):
 ∃(F:Finset C)(K:C→Set C)(δ μ B:ℝ),0<δ ∧ 0<μ ∧ 0≤B ∧
 (∀y,∃i∈F,y∈K i) ∧ ∀i∈F,IsCompact (K i) ∧ K i⊆(a i).source ∩ other i ∧
 IsCompact ((a i) '' K i) ∧ (a i) '' K i⊆room i ∧
 ∃ rp m rj M:ℝ,δ≤rp ∧ μ≤m ∧ δ≤rj ∧ M≤B ∧ P i ((a i) '' K i) rp m ∧ J i ((a i) '' K i) rj M:=by
 classical
 let v (i:C):Set C:=(a i).source ∩ (a i) ⁻¹' room i
 have vo(i:C):IsOpen (v i):=(a i).continuousOn.isOpen_inter_preimage (a i).open_source (op i)
 let h (i:C):=(a i).restr (v i ∩ other i)
 have src(i:C):(h i).source=v i∩other i:=
     ((a i).restr_source' _ ((vo i).inter (openOther i))).trans (inter_eq_right.mpr (fun _ hx=>hx.1.1))
 have sel(i:C):i∈(h i).source:=by rw [src];exact ⟨⟨live i,self i⟩,otherLive i⟩
 obtain ⟨F,K₀,_,_,inside,covers,_⟩:=c30rTod5_the_actual_angle_cover_uses_one_positive_width_and_only_compact_receiving_subrooms
   h sel (fun _ _ _=>True) (fun _ _ _ _=>⟨1,zero_lt_one,fun _ _ _ _=>True.intro⟩)
 let K (i:C):Set C:=if i∈F then K₀ i else ∅
 have good(i:C):IsCompact (K i) ∧ K i⊆v i∩other i:=by
   by_cases hi:i∈F
   · rw [show K i=K₀ i by simp [K,hi],←src]
     exact inside i hi
   · rw [show K i=∅ by simp [K,hi]];exact ⟨isCompact_empty,empty_subset _⟩
 have ac(i:C):IsCompact ((a i) '' K i):=(good i).1.image_of_continuousOn ((a i).continuousOn.mono (fun _ hx=>((good i).2 hx).1.1))
 have land(i:C):(a i) '' K i⊆room i:=by rintro _ ⟨y,hy,rfl⟩;exact ((good i).2 hy).1.2
 choose rp rp0 m m0 pay using fun i:C=>(loc i _ (ac i) (land i)).1
 choose rj rj0 B B0 jet using fun i:C=>(loc i _ (ac i) (land i)).2
 have lower(f:C→ℝ)(fp:∀i,0<f i)(s:Finset C):∃d>0,∀i∈s,d≤f i:=by
   induction s using Finset.induction_on with
   | empty=>exact ⟨1,zero_lt_one,by simp⟩
   | @insert i s hi ih=>
     obtain ⟨r,rp',bound⟩:=ih
     refine ⟨min r (f i),lt_min rp' (fp i),?_⟩
     intro j hj;rcases Finset.mem_insert.mp hj with rfl|hj
     · exact min_le_right _ _
     · exact (min_le_left _ _).trans (bound j hj)
 obtain ⟨δ,dp,lo⟩:=lower (fun i=>min (rp i) (rj i)) (fun i=>lt_min (rp0 i) (rj0 i)) F
 obtain ⟨μ,mp,mg⟩:=lower m m0 F
 refine ⟨F,K,δ,μ,∑i∈F,B i,dp,mp,Finset.sum_nonneg (fun i _=>B0 i),?_,?_⟩
 · intro y;obtain ⟨i,hi,hy⟩:=covers y
   exact ⟨i,hi,by simpa only [K,if_pos hi] using hy⟩
 · intro i hi
   exact ⟨(good i).1,fun y hy=>⟨((good i).2 hy).1.1,((good i).2 hy).2⟩,ac i,land i,
     rp i,m i,rj i,B i,(lo i hi).trans (min_le_left _ _),mg i hi,(lo i hi).trans (min_le_right _ _),
     Finset.single_le_sum (fun j _=>B0 j) hi,pay i,jet i⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_compact_angular_body_has_one_finite_real_receiving_cover_one_late_cut_and_joint_bounds_for_the_actual_power_pressure_and_full_first_jet
