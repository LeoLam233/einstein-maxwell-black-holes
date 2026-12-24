import C30RTod6TheActualNonstationaryWeakGraphEquationPaysAUniformInteriorHolderGainForEachTrueSpatialWordOfTheSameRoof
import TOD4_GRAPH_ACTUAL_NATIVE_MULTILINEAR_PRICE_FROM_CARTESIAN_WORDS_R4
import TOD4_GRAPH_APPENDIX_ACTUAL_AXIS_WORD_FINITE_R5
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace Matrix
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "J" => ActualGraphFullJet

private theorem commonFiniteRealWordRoomMQ {E M:Type*}(a:V)(α R:ℝ)(rp:0<R)(w:M→E→V→ℝ)
 (s:Finset M)(h:∀i∈s,∃r>0,∃c≥0,∀e,ActualGraphLocalScalarHolderBound (ball a r) α c (w i e)):
 ∃r>0,r≤R ∧ ∃C≥0,∀i∈s,∀e,ActualGraphLocalScalarHolderBound (ball a r) α C (w i e):=by
 classical
 induction s using Finset.induction_on with
 | empty=>exact ⟨R,rp,le_rfl,0,le_rfl,by simp⟩
 | insert i s no ih=>
   obtain ⟨r,rp',c,cp,one⟩:=h i (Finset.mem_insert_self i s)
   obtain ⟨t,tp,tR,D,Dp,many⟩:=ih (fun k hk=>h k (Finset.mem_insert_of_mem hk))
   refine ⟨min r t,lt_min rp' tp,(min_le_right _ _).trans tR,c+D,add_nonneg cp Dp,?_⟩
   intro k hk e
   rcases Finset.mem_insert.mp hk with eq|m
   · subst k
     exact actualGraph_Holder_local_mono_constant _ α _ _ (le_add_of_nonneg_right Dp) _ (actualGraph_local_Holder_mono_domain _ _ (ball_subset_ball (min_le_left _ _)) α c _ (one e))
   · exact actualGraph_Holder_local_mono_constant _ α _ _ (le_add_of_nonneg_left cp) _ (actualGraph_local_Holder_mono_domain _ _ (ball_subset_ball (min_le_right _ _)) α D _ (many k m e))

/-- Each fixed compact K is kept first.  At any finite order we may choose
new constants and a finite neighborhood cover of K; no infimum of
infinitely many smoothing radii is ever taken.  The same nonlinear weak
equation and the real time-dependent source persist throughout the
induction. -/
theorem c30rTod6_the_actual_buffered_smooth_nonlinear_graph_family_has_uniform_spatial_frechet_jets_of_every_prescribed_order_on_each_preassigned_interior_compact
 {T:Type*}[Nonempty T](Ω:Opens V)(α ℓ B:ℝ)(ap:0<α)(a1:α<1)(lp:0<ℓ)(bp:0≤B)
 (u:T→V→ℝ)(O:T→Set J)(op:∀e,IsOpen (O e))(F:T→Ix3→J→ℝ)(G:T→J→ℝ)
 (fs:∀e i,ContDiffOn ℝ ∞ (F e i) (O e))(gs:∀e,ContDiffOn ℝ ∞ (G e) (O e)):
 let j:=fun e=>actualGraphFullJetDisplay (u e)
 let A:=fun e=>actualGraphJetLeadingMatrix (F e) (j e)
 (∀e,ContDiffOn ℝ ∞ (u e) Ω)→(∀e,MapsTo (j e) Ω (O e))→
 (∀e φ,SmoothLocalTest Ω φ→(∫x,stationaryGraphWeakIntegrand (fun y i=>F e i (j e y)) (G e∘j e) φ x)=0)→
 (∃c≥0,∀e x,x∈Ω→‖fderiv ℝ (j e) x‖≤c)→
 (∀n:ℕ,∃c≥0,∀e x,x∈Ω→(∀i,‖iteratedFDeriv ℝ n (F e i) (j e x)‖≤c) ∧ ‖iteratedFDeriv ℝ n (G e) (j e x)‖≤c)→
 (∀I:List Ix3,I.length≤2→∃C≥0,∀e,ActualGraphLocalScalarHolderBound Ω α C (actualGraphIteratedAxisDerivative I (u e)))→
 (∀e x,x∈Ω→∀i j,A e x i j=A e x j i)→
 (∀e x,x∈Ω→∀v:V,ℓ*‖v‖^2≤spinPhysicalQuadratic (A e x) (fun i=>v i))→
 (∀e i j,ActualGraphLocalScalarHolderBound Ω α B (fun x=>A e x i j))→
 ∀K:Set V,IsCompact K→K⊆Ω→∀n:ℕ,∃C≥0,∀e x,x∈K→‖iteratedFDeriv ℝ n (u e) x‖≤C:=by
 classical
 intro j A uc inO weak jbd jets base sy el aH
 obtain ⟨L,Lp,hL⟩:=jbd
 let word:=fun (I:List Ix3) e=>actualGraphIteratedAxisDerivative I (u e)
 have localGain(n:ℕ)(x:V)(hx:x∈Ω):∃r>0,∃C≥0,∀I:List Ix3,I.length≤n+2→∀e,ActualGraphLocalScalarHolderBound (ball x r) α C (word I e):=by
   obtain ⟨s,sp,so⟩:=Metric.isOpen_iff.mp Ω.isOpen x hx
   induction n with
   | zero=>
     have each(I:List Ix3)(h:I∈actualGraphAxisWords 2):∃r>0,∃C≥0,∀e,ActualGraphLocalScalarHolderBound (ball x r) α C (word I e):=by
       obtain ⟨C,Cp,est⟩:=base I ((actualGraph_axis_words_membership 2 I).mp h)
       exact ⟨s,sp,C,Cp,fun e=>actualGraph_local_Holder_mono_domain _ _ so _ _ _ (est e)⟩
     obtain ⟨r,rp,_,C,Cp,paid⟩:=commonFiniteRealWordRoomMQ x α s sp word _ each
     exact ⟨r,rp,C,Cp,fun I h=>paid I ((actualGraph_axis_words_membership 2 I).2 h)⟩
   | succ n ih=>
     obtain ⟨t,tp,D,Dp,prev⟩:=ih
     let R:=min (min (s/3) t) (1/2)
     have rp:0<R:=lt_min (lt_min (div_pos sp (by norm_num)) tp) (by norm_num)
     have rhalf:R≤1/2:=min_le_right _ _
     have rt:R≤t:=(min_le_left _ _).trans (min_le_right _ _)
     have rs:R≤s/3:=(min_le_left _ _).trans (min_le_left _ _)
     have extra:ball x (2*R)⊆(Ω:Set V):=(ball_subset_ball (by linarith only [rs,sp])).trans so
     have inside:ball x R⊆(Ω:Set V):=(ball_subset_ball (by linarith only [rp]:R≤2*R)).trans extra
     have weak'(e:T)(φ:V→ℝ)(hp:SmoothLocalTest (⟨ball x (2*R),isOpen_ball⟩:Opens V) φ): (∫y,stationaryGraphWeakIntegrand (fun y i=>F e i (j e y)) (G e∘j e) φ y)=0:=
       weak e φ ⟨hp.1,hp.2.1,hp.2.2.trans extra⟩
     have next(I:List Ix3)(m:I∈actualGraphAxisWords ((n+1)+2)):∃r>0,∃C≥0,∀e,ActualGraphLocalScalarHolderBound (ball x r) α C (word I e):=by
       have len:=(actualGraph_axis_words_membership _ I).mp m
       by_cases short:I.length≤n+2
       · exact ⟨t,tp,D,Dp,prev I short⟩
       · obtain h: I.length=(n+1)+2:=by omega
         cases I with
         | nil=>simp at short
         | cons i I=>
           cases I with
           | nil=>simp at h
           | cons k I=>
             have il:I.length=n+1:=by simpa only [List.length_cons,Nat.add_left_inj] using h
             have ne:I≠[]:=fun eq=>by simp [eq] at il
             obtain ⟨r,rp',_,C,Cp,hess⟩:=c30rTod6_the_true_smooth_nonlinear_graph_family_gains_two_holder_derivatives_of_each_fixed_word_on_a_common_interior_ball x R α ℓ B rp rhalf ap a1 lp bp u O op F G fs gs I ne
               (fun e=>(uc e).mono extra) (fun e y hy=>inO e (extra hy)) weak'
               ⟨L,Lp,fun e y hy=>hL e y (inside hy)⟩ (fun t=>by obtain ⟨c,cp,g⟩:=jets t;exact ⟨c,cp,fun e y hy=>g e y (inside hy)⟩)
               (fun K kh=>⟨D,Dp,fun e=>actualGraph_local_Holder_mono_domain _ _ (ball_subset_ball rt) α D _ (prev K (by omega) e)⟩)
               (fun e y hy=>sy e y (inside hy)) (fun e y hy=>el e y (inside hy))
               (fun e a b=>actualGraph_local_Holder_mono_domain _ _ inside α B _ (aH e a b))
             exact ⟨r,rp',C,Cp,fun e=>hess e i k⟩
     obtain ⟨r,rp',_,C,Cp,paid⟩:=commonFiniteRealWordRoomMQ x α R rp word _ next
     exact ⟨r,rp',C,Cp,fun I h=>paid I ((actualGraph_axis_words_membership _ I).2 h)⟩
 intro K compact sub n
 choose r rp c cp words using (fun x:↥K=>localGain n x.val (sub x.property))
 have covers:K⊆⋃x:↥K,ball x.val (r x):=fun y hy=>mem_iUnion.mpr ⟨⟨y,hy⟩,mem_ball_self (rp _)⟩
 obtain ⟨s,cover⟩:=compact.elim_finite_subcover (fun x:↥K=>ball x.val (r x)) (fun _=>isOpen_ball) covers
 let C:=∑a∈s,c a
 have cp':0≤C:=Finset.sum_nonneg fun a _=>cp a
 refine ⟨(3:ℝ)^n*C,mul_nonneg (by positivity) cp',?_⟩
 intro e x hx
 obtain ⟨a,here⟩:=mem_iUnion.mp (cover hx)
 obtain ⟨ha,near⟩:=mem_iUnion.mp here
 apply actualOuter_native_iterated_jet_norm_from_original_cartesian_words Ω Ω.isOpen _ (uc e) n x (sub hx) C cp'
 intro I hi
 rw [actualOuter_rest_original_cartesian_words_are_same_words]
 exact ((words a I (by omega) e).1 x near).trans (Finset.single_le_sum (fun a _=>cp a) ha)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_actual_buffered_smooth_nonlinear_graph_family_has_uniform_spatial_frechet_jets_of_every_prescribed_order_on_each_preassigned_interior_compact
