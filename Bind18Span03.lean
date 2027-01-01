import Word17Vectors
import Bind17Check000
import Bind17Check001
import Bind17Check002
import Bind17Check003
import Bind17Check004
import Bind17Check005
import Bind17Check006
import Bind17Check007
import Bind17Check008
import Bind17Check009
import Bind17Check010
import Bind17Check011
import Bind17Check012
import Bind17Check013
import Bind17Check014
import Bind17Check015
import Bind17Check016
import Bind17Check017
import Bind17Check018
import Bind17Check019
import Bind17Check020
import Bind17Check021
import Bind17Check022
import Bind17Check023
import Bind17Check024
import Bind17Check025
import Bind17Check026
import Bind17Check027
import Bind17Check028
import Bind17Check029
import Bind17Check030
import Bind17Check031
import Bind17Check032
import Bind17Check033
import Bind17Check034
import Bind17Check035
import Bind17Check036
import Bind17Check037
import Bind17Check038
import Bind17Check039
import Bind17Check040
import Bind17Check041
import Bind17Check042
import Bind17Check043
import Bind17Check044
import Bind17Check045
import Bind17Check046
import Bind17Check047

namespace Selection
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem bind18_span_03 : ∀ i, 119 ≤ i → i < 238 → word17nzVector i = pack17Left (fx17Read bind17W) (fx17Filled bind17A (-dot17Pair i)) := by
  have merge (P : ℕ → Prop) (a b c : ℕ)
      (h : ∀ i, a ≤ i → i < b → P i) (g : ∀ i, b ≤ i → i < c → P i) :
      ∀ i, a ≤ i → i < c → P i := by
    intro i hi hi'
    rcases lt_or_ge i b with e|e
    · exact h i hi e
    exact g i e hi'
  have one (P : ℕ → Prop) (a : ℕ) (h : P a) : ∀ i, a ≤ i → i < a+1 → P i := by
    intro i hi hi'
    have : i = a := by omega
    exact this.symm ▸ h
  let P := fun i : ℕ => word17nzVector i = pack17Left (fx17Read bind17W) (fx17Filled bind17A (-dot17Pair i))
  exact
    (merge P 119 178 238
      (merge P 119 148 178
        (merge P 119 133 148
          (merge P 119 126 133
            (merge P 119 122 126
              (merge P 119 120 122
                (one P 119 (by exact (show word17nzVector 119 = word17nzData119 by decide +kernel).trans (by exact bind17_nz_119)))
                (merge P 120 121 122
                  (one P 120 (by exact (show word17nzVector 120 = word17nzData120 by decide +kernel).trans (by exact bind17_nz_120)))
                  (one P 121 (by exact (show word17nzVector 121 = word17nzData121 by decide +kernel).trans (by exact bind17_nz_121)))))
              (merge P 122 124 126
                (merge P 122 123 124
                  (one P 122 (by exact (show word17nzVector 122 = word17nzData122 by decide +kernel).trans (by exact bind17_nz_122)))
                  (one P 123 (by exact (show word17nzVector 123 = word17nzData123 by decide +kernel).trans (by exact bind17_nz_123))))
                (merge P 124 125 126
                  (one P 124 (by exact (show word17nzVector 124 = word17nzData124 by decide +kernel).trans (by exact bind17_nz_124)))
                  (one P 125 (by exact (show word17nzVector 125 = word17nzData125 by decide +kernel).trans (by exact bind17_nz_125))))))
            (merge P 126 129 133
              (merge P 126 127 129
                (one P 126 (by exact (show word17nzVector 126 = word17nzData126 by decide +kernel).trans (by exact bind17_nz_126)))
                (merge P 127 128 129
                  (one P 127 (by exact (show word17nzVector 127 = word17nzData127 by decide +kernel).trans (by exact bind17_nz_127)))
                  (one P 128 (by exact (show word17nzVector 128 = word17nzData128 by decide +kernel).trans (by exact bind17_nz_128)))))
              (merge P 129 131 133
                (merge P 129 130 131
                  (one P 129 (by exact (show word17nzVector 129 = word17nzData129 by decide +kernel).trans (by exact bind17_nz_129)))
                  (one P 130 (by exact (show word17nzVector 130 = word17nzData130 by decide +kernel).trans (by exact bind17_nz_130))))
                (merge P 131 132 133
                  (one P 131 (by exact (show word17nzVector 131 = word17nzData131 by decide +kernel).trans (by exact bind17_nz_131)))
                  (one P 132 (by exact (show word17nzVector 132 = word17nzData132 by decide +kernel).trans (by exact bind17_nz_132)))))))
          (merge P 133 140 148
            (merge P 133 136 140
              (merge P 133 134 136
                (one P 133 (by exact (show word17nzVector 133 = word17nzData133 by decide +kernel).trans (by exact bind17_nz_133)))
                (merge P 134 135 136
                  (one P 134 (by exact (show word17nzVector 134 = word17nzData134 by decide +kernel).trans (by exact bind17_nz_134)))
                  (one P 135 (by exact (show word17nzVector 135 = word17nzData135 by decide +kernel).trans (by exact bind17_nz_135)))))
              (merge P 136 138 140
                (merge P 136 137 138
                  (one P 136 (by exact (show word17nzVector 136 = word17nzData136 by decide +kernel).trans (by exact bind17_nz_136)))
                  (one P 137 (by exact (show word17nzVector 137 = word17nzData137 by decide +kernel).trans (by exact bind17_nz_137))))
                (merge P 138 139 140
                  (one P 138 (by exact (show word17nzVector 138 = word17nzData138 by decide +kernel).trans (by exact bind17_nz_138)))
                  (one P 139 (by exact (show word17nzVector 139 = word17nzData139 by decide +kernel).trans (by exact bind17_nz_139))))))
            (merge P 140 144 148
              (merge P 140 142 144
                (merge P 140 141 142
                  (one P 140 (by exact (show word17nzVector 140 = word17nzData140 by decide +kernel).trans (by exact bind17_nz_140)))
                  (one P 141 (by exact (show word17nzVector 141 = word17nzData141 by decide +kernel).trans (by exact bind17_nz_141))))
                (merge P 142 143 144
                  (one P 142 (by exact (show word17nzVector 142 = word17nzData142 by decide +kernel).trans (by exact bind17_nz_142)))
                  (one P 143 (by exact (show word17nzVector 143 = word17nzData143 by decide +kernel).trans (by exact bind17_nz_143)))))
              (merge P 144 146 148
                (merge P 144 145 146
                  (one P 144 (by exact (show word17nzVector 144 = word17nzData144 by decide +kernel).trans (by exact bind17_nz_144)))
                  (one P 145 (by exact (show word17nzVector 145 = word17nzData145 by decide +kernel).trans (by exact bind17_nz_145))))
                (merge P 146 147 148
                  (one P 146 (by exact (show word17nzVector 146 = word17nzData146 by decide +kernel).trans (by exact bind17_nz_146)))
                  (one P 147 (by exact (show word17nzVector 147 = word17nzData147 by decide +kernel).trans (by exact bind17_nz_147))))))))
        (merge P 148 163 178
          (merge P 148 155 163
            (merge P 148 151 155
              (merge P 148 149 151
                (one P 148 (by exact (show word17nzVector 148 = word17nzData148 by decide +kernel).trans (by exact bind17_nz_148)))
                (merge P 149 150 151
                  (one P 149 (by exact (show word17nzVector 149 = word17nzData149 by decide +kernel).trans (by exact bind17_nz_149)))
                  (one P 150 (by exact (show word17nzVector 150 = word17nzData150 by decide +kernel).trans (by exact bind17_nz_150)))))
              (merge P 151 153 155
                (merge P 151 152 153
                  (one P 151 (by exact (show word17nzVector 151 = word17nzData151 by decide +kernel).trans (by exact bind17_nz_151)))
                  (one P 152 (by exact (show word17nzVector 152 = word17nzData152 by decide +kernel).trans (by exact bind17_nz_152))))
                (merge P 153 154 155
                  (one P 153 (by exact (show word17nzVector 153 = word17nzData153 by decide +kernel).trans (by exact bind17_nz_153)))
                  (one P 154 (by exact (show word17nzVector 154 = word17nzData154 by decide +kernel).trans (by exact bind17_nz_154))))))
            (merge P 155 159 163
              (merge P 155 157 159
                (merge P 155 156 157
                  (one P 155 (by exact (show word17nzVector 155 = word17nzData155 by decide +kernel).trans (by exact bind17_nz_155)))
                  (one P 156 (by exact (show word17nzVector 156 = word17nzData156 by decide +kernel).trans (by exact bind17_nz_156))))
                (merge P 157 158 159
                  (one P 157 (by exact (show word17nzVector 157 = word17nzData157 by decide +kernel).trans (by exact bind17_nz_157)))
                  (one P 158 (by exact (show word17nzVector 158 = word17nzData158 by decide +kernel).trans (by exact bind17_nz_158)))))
              (merge P 159 161 163
                (merge P 159 160 161
                  (one P 159 (by exact (show word17nzVector 159 = word17nzData159 by decide +kernel).trans (by exact bind17_nz_159)))
                  (one P 160 (by exact (show word17nzVector 160 = word17nzData160 by decide +kernel).trans (by exact bind17_nz_160))))
                (merge P 161 162 163
                  (one P 161 (by exact (show word17nzVector 161 = word17nzData161 by decide +kernel).trans (by exact bind17_nz_161)))
                  (one P 162 (by exact (show word17nzVector 162 = word17nzData162 by decide +kernel).trans (by exact bind17_nz_162)))))))
          (merge P 163 170 178
            (merge P 163 166 170
              (merge P 163 164 166
                (one P 163 (by exact (show word17nzVector 163 = word17nzData163 by decide +kernel).trans (by exact bind17_nz_163)))
                (merge P 164 165 166
                  (one P 164 (by exact (show word17nzVector 164 = word17nzData164 by decide +kernel).trans (by exact bind17_nz_164)))
                  (one P 165 (by exact (show word17nzVector 165 = word17nzData165 by decide +kernel).trans (by exact bind17_nz_165)))))
              (merge P 166 168 170
                (merge P 166 167 168
                  (one P 166 (by exact (show word17nzVector 166 = word17nzData166 by decide +kernel).trans (by exact bind17_nz_166)))
                  (one P 167 (by exact (show word17nzVector 167 = word17nzData167 by decide +kernel).trans (by exact bind17_nz_167))))
                (merge P 168 169 170
                  (one P 168 (by exact (show word17nzVector 168 = word17nzData168 by decide +kernel).trans (by exact bind17_nz_168)))
                  (one P 169 (by exact (show word17nzVector 169 = word17nzData169 by decide +kernel).trans (by exact bind17_nz_169))))))
            (merge P 170 174 178
              (merge P 170 172 174
                (merge P 170 171 172
                  (one P 170 (by exact (show word17nzVector 170 = word17nzData170 by decide +kernel).trans (by exact bind17_nz_170)))
                  (one P 171 (by exact (show word17nzVector 171 = word17nzData171 by decide +kernel).trans (by exact bind17_nz_171))))
                (merge P 172 173 174
                  (one P 172 (by exact (show word17nzVector 172 = word17nzData172 by decide +kernel).trans (by exact bind17_nz_172)))
                  (one P 173 (by exact (show word17nzVector 173 = word17nzData173 by decide +kernel).trans (by exact bind17_nz_173)))))
              (merge P 174 176 178
                (merge P 174 175 176
                  (one P 174 (by exact (show word17nzVector 174 = word17nzData174 by decide +kernel).trans (by exact bind17_nz_174)))
                  (one P 175 (by exact (show word17nzVector 175 = word17nzData175 by decide +kernel).trans (by exact bind17_nz_175))))
                (merge P 176 177 178
                  (one P 176 (by exact (show word17nzVector 176 = word17nzData176 by decide +kernel).trans (by exact bind17_nz_176)))
                  (one P 177 (by exact (show word17nzVector 177 = word17nzData177 by decide +kernel).trans (by exact bind17_nz_177)))))))))
      (merge P 178 208 238
        (merge P 178 193 208
          (merge P 178 185 193
            (merge P 178 181 185
              (merge P 178 179 181
                (one P 178 (by exact (show word17nzVector 178 = word17nzData178 by decide +kernel).trans (by exact bind17_nz_178)))
                (merge P 179 180 181
                  (one P 179 (by exact (show word17nzVector 179 = word17nzData179 by decide +kernel).trans (by exact bind17_nz_179)))
                  (one P 180 (by exact (show word17nzVector 180 = word17nzData180 by decide +kernel).trans (by exact bind17_nz_180)))))
              (merge P 181 183 185
                (merge P 181 182 183
                  (one P 181 (by exact (show word17nzVector 181 = word17nzData181 by decide +kernel).trans (by exact bind17_nz_181)))
                  (one P 182 (by exact (show word17nzVector 182 = word17nzData182 by decide +kernel).trans (by exact bind17_nz_182))))
                (merge P 183 184 185
                  (one P 183 (by exact (show word17nzVector 183 = word17nzData183 by decide +kernel).trans (by exact bind17_nz_183)))
                  (one P 184 (by exact (show word17nzVector 184 = word17nzData184 by decide +kernel).trans (by exact bind17_nz_184))))))
            (merge P 185 189 193
              (merge P 185 187 189
                (merge P 185 186 187
                  (one P 185 (by exact (show word17nzVector 185 = word17nzData185 by decide +kernel).trans (by exact bind17_nz_185)))
                  (one P 186 (by exact (show word17nzVector 186 = word17nzData186 by decide +kernel).trans (by exact bind17_nz_186))))
                (merge P 187 188 189
                  (one P 187 (by exact (show word17nzVector 187 = word17nzData187 by decide +kernel).trans (by exact bind17_nz_187)))
                  (one P 188 (by exact (show word17nzVector 188 = word17nzData188 by decide +kernel).trans (by exact bind17_nz_188)))))
              (merge P 189 191 193
                (merge P 189 190 191
                  (one P 189 (by exact (show word17nzVector 189 = word17nzData189 by decide +kernel).trans (by exact bind17_nz_189)))
                  (one P 190 (by exact (show word17nzVector 190 = word17nzData190 by decide +kernel).trans (by exact bind17_nz_190))))
                (merge P 191 192 193
                  (one P 191 (by exact (show word17nzVector 191 = word17nzData191 by decide +kernel).trans (by exact bind17_nz_191)))
                  (one P 192 (by exact (show word17nzVector 192 = word17nzData192 by decide +kernel).trans (by exact bind17_nz_192)))))))
          (merge P 193 200 208
            (merge P 193 196 200
              (merge P 193 194 196
                (one P 193 (by exact (show word17nzVector 193 = word17nzData193 by decide +kernel).trans (by exact bind17_nz_193)))
                (merge P 194 195 196
                  (one P 194 (by exact (show word17nzVector 194 = word17nzData194 by decide +kernel).trans (by exact bind17_nz_194)))
                  (one P 195 (by exact (show word17nzVector 195 = word17nzData195 by decide +kernel).trans (by exact bind17_nz_195)))))
              (merge P 196 198 200
                (merge P 196 197 198
                  (one P 196 (by exact (show word17nzVector 196 = word17nzData196 by decide +kernel).trans (by exact bind17_nz_196)))
                  (one P 197 (by exact (show word17nzVector 197 = word17nzData197 by decide +kernel).trans (by exact bind17_nz_197))))
                (merge P 198 199 200
                  (one P 198 (by exact (show word17nzVector 198 = word17nzData198 by decide +kernel).trans (by exact bind17_nz_198)))
                  (one P 199 (by exact (show word17nzVector 199 = word17nzData199 by decide +kernel).trans (by exact bind17_nz_199))))))
            (merge P 200 204 208
              (merge P 200 202 204
                (merge P 200 201 202
                  (one P 200 (by exact (show word17nzVector 200 = word17nzData200 by decide +kernel).trans (by exact bind17_nz_200)))
                  (one P 201 (by exact (show word17nzVector 201 = word17nzData201 by decide +kernel).trans (by exact bind17_nz_201))))
                (merge P 202 203 204
                  (one P 202 (by exact (show word17nzVector 202 = word17nzData202 by decide +kernel).trans (by exact bind17_nz_202)))
                  (one P 203 (by exact (show word17nzVector 203 = word17nzData203 by decide +kernel).trans (by exact bind17_nz_203)))))
              (merge P 204 206 208
                (merge P 204 205 206
                  (one P 204 (by exact (show word17nzVector 204 = word17nzData204 by decide +kernel).trans (by exact bind17_nz_204)))
                  (one P 205 (by exact (show word17nzVector 205 = word17nzData205 by decide +kernel).trans (by exact bind17_nz_205))))
                (merge P 206 207 208
                  (one P 206 (by exact (show word17nzVector 206 = word17nzData206 by decide +kernel).trans (by exact bind17_nz_206)))
                  (one P 207 (by exact (show word17nzVector 207 = word17nzData207 by decide +kernel).trans (by exact bind17_nz_207))))))))
        (merge P 208 223 238
          (merge P 208 215 223
            (merge P 208 211 215
              (merge P 208 209 211
                (one P 208 (by exact (show word17nzVector 208 = word17nzData208 by decide +kernel).trans (by exact bind17_nz_208)))
                (merge P 209 210 211
                  (one P 209 (by exact (show word17nzVector 209 = word17nzData209 by decide +kernel).trans (by exact bind17_nz_209)))
                  (one P 210 (by exact (show word17nzVector 210 = word17nzData210 by decide +kernel).trans (by exact bind17_nz_210)))))
              (merge P 211 213 215
                (merge P 211 212 213
                  (one P 211 (by exact (show word17nzVector 211 = word17nzData211 by decide +kernel).trans (by exact bind17_nz_211)))
                  (one P 212 (by exact (show word17nzVector 212 = word17nzData212 by decide +kernel).trans (by exact bind17_nz_212))))
                (merge P 213 214 215
                  (one P 213 (by exact (show word17nzVector 213 = word17nzData213 by decide +kernel).trans (by exact bind17_nz_213)))
                  (one P 214 (by exact (show word17nzVector 214 = word17nzData214 by decide +kernel).trans (by exact bind17_nz_214))))))
            (merge P 215 219 223
              (merge P 215 217 219
                (merge P 215 216 217
                  (one P 215 (by exact (show word17nzVector 215 = word17nzData215 by decide +kernel).trans (by exact bind17_nz_215)))
                  (one P 216 (by exact (show word17nzVector 216 = word17nzData216 by decide +kernel).trans (by exact bind17_nz_216))))
                (merge P 217 218 219
                  (one P 217 (by exact (show word17nzVector 217 = word17nzData217 by decide +kernel).trans (by exact bind17_nz_217)))
                  (one P 218 (by exact (show word17nzVector 218 = word17nzData218 by decide +kernel).trans (by exact bind17_nz_218)))))
              (merge P 219 221 223
                (merge P 219 220 221
                  (one P 219 (by exact (show word17nzVector 219 = word17nzData219 by decide +kernel).trans (by exact bind17_nz_219)))
                  (one P 220 (by exact (show word17nzVector 220 = word17nzData220 by decide +kernel).trans (by exact bind17_nz_220))))
                (merge P 221 222 223
                  (one P 221 (by exact (show word17nzVector 221 = word17nzData221 by decide +kernel).trans (by exact bind17_nz_221)))
                  (one P 222 (by exact (show word17nzVector 222 = word17nzData222 by decide +kernel).trans (by exact bind17_nz_222)))))))
          (merge P 223 230 238
            (merge P 223 226 230
              (merge P 223 224 226
                (one P 223 (by exact (show word17nzVector 223 = word17nzData223 by decide +kernel).trans (by exact bind17_nz_223)))
                (merge P 224 225 226
                  (one P 224 (by exact (show word17nzVector 224 = word17nzData224 by decide +kernel).trans (by exact bind17_nz_224)))
                  (one P 225 (by exact (show word17nzVector 225 = word17nzData225 by decide +kernel).trans (by exact bind17_nz_225)))))
              (merge P 226 228 230
                (merge P 226 227 228
                  (one P 226 (by exact (show word17nzVector 226 = word17nzData226 by decide +kernel).trans (by exact bind17_nz_226)))
                  (one P 227 (by exact (show word17nzVector 227 = word17nzData227 by decide +kernel).trans (by exact bind17_nz_227))))
                (merge P 228 229 230
                  (one P 228 (by exact (show word17nzVector 228 = word17nzData228 by decide +kernel).trans (by exact bind17_nz_228)))
                  (one P 229 (by exact (show word17nzVector 229 = word17nzData229 by decide +kernel).trans (by exact bind17_nz_229))))))
            (merge P 230 234 238
              (merge P 230 232 234
                (merge P 230 231 232
                  (one P 230 (by exact (show word17nzVector 230 = word17nzData230 by decide +kernel).trans (by exact bind17_nz_230)))
                  (one P 231 (by exact (show word17nzVector 231 = word17nzData231 by decide +kernel).trans (by exact bind17_nz_231))))
                (merge P 232 233 234
                  (one P 232 (by exact (show word17nzVector 232 = word17nzData232 by decide +kernel).trans (by exact bind17_nz_232)))
                  (one P 233 (by exact (show word17nzVector 233 = word17nzData233 by decide +kernel).trans (by exact bind17_nz_233)))))
              (merge P 234 236 238
                (merge P 234 235 236
                  (one P 234 (by exact (show word17nzVector 234 = word17nzData234 by decide +kernel).trans (by exact bind17_nz_234)))
                  (one P 235 (by exact (show word17nzVector 235 = word17nzData235 by decide +kernel).trans (by exact bind17_nz_235))))
                (merge P 236 237 238
                  (one P 236 (by exact (show word17nzVector 236 = word17nzData236 by decide +kernel).trans (by exact bind17_nz_236)))
                  (one P 237 (by exact (show word17nzVector 237 = word17nzData237 by decide +kernel).trans (by exact bind17_nz_237))))))))))

end Selection
