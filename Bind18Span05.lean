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

theorem bind18_span_05 : ∀ i, 119 ≤ i → i < 238 → word17zVector i = pack17Right (fx17Filled bind17A (dot17Pair i)) := by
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
  let P := fun i : ℕ => word17zVector i = pack17Right (fx17Filled bind17A (dot17Pair i))
  exact
    (merge P 119 178 238
      (merge P 119 148 178
        (merge P 119 133 148
          (merge P 119 126 133
            (merge P 119 122 126
              (merge P 119 120 122
                (one P 119 (by exact (show word17zVector 119 = word17zData119 by decide +kernel).trans (by exact bind17_z_119)))
                (merge P 120 121 122
                  (one P 120 (by exact (show word17zVector 120 = word17zData120 by decide +kernel).trans (by exact bind17_z_120)))
                  (one P 121 (by exact (show word17zVector 121 = word17zData121 by decide +kernel).trans (by exact bind17_z_121)))))
              (merge P 122 124 126
                (merge P 122 123 124
                  (one P 122 (by exact (show word17zVector 122 = word17zData122 by decide +kernel).trans (by exact bind17_z_122)))
                  (one P 123 (by exact (show word17zVector 123 = word17zData123 by decide +kernel).trans (by exact bind17_z_123))))
                (merge P 124 125 126
                  (one P 124 (by exact (show word17zVector 124 = word17zData124 by decide +kernel).trans (by exact bind17_z_124)))
                  (one P 125 (by exact (show word17zVector 125 = word17zData125 by decide +kernel).trans (by exact bind17_z_125))))))
            (merge P 126 129 133
              (merge P 126 127 129
                (one P 126 (by exact (show word17zVector 126 = word17zData126 by decide +kernel).trans (by exact bind17_z_126)))
                (merge P 127 128 129
                  (one P 127 (by exact (show word17zVector 127 = word17zData127 by decide +kernel).trans (by exact bind17_z_127)))
                  (one P 128 (by exact (show word17zVector 128 = word17zData128 by decide +kernel).trans (by exact bind17_z_128)))))
              (merge P 129 131 133
                (merge P 129 130 131
                  (one P 129 (by exact (show word17zVector 129 = word17zData129 by decide +kernel).trans (by exact bind17_z_129)))
                  (one P 130 (by exact (show word17zVector 130 = word17zData130 by decide +kernel).trans (by exact bind17_z_130))))
                (merge P 131 132 133
                  (one P 131 (by exact (show word17zVector 131 = word17zData131 by decide +kernel).trans (by exact bind17_z_131)))
                  (one P 132 (by exact (show word17zVector 132 = word17zData132 by decide +kernel).trans (by exact bind17_z_132)))))))
          (merge P 133 140 148
            (merge P 133 136 140
              (merge P 133 134 136
                (one P 133 (by exact (show word17zVector 133 = word17zData133 by decide +kernel).trans (by exact bind17_z_133)))
                (merge P 134 135 136
                  (one P 134 (by exact (show word17zVector 134 = word17zData134 by decide +kernel).trans (by exact bind17_z_134)))
                  (one P 135 (by exact (show word17zVector 135 = word17zData135 by decide +kernel).trans (by exact bind17_z_135)))))
              (merge P 136 138 140
                (merge P 136 137 138
                  (one P 136 (by exact (show word17zVector 136 = word17zData136 by decide +kernel).trans (by exact bind17_z_136)))
                  (one P 137 (by exact (show word17zVector 137 = word17zData137 by decide +kernel).trans (by exact bind17_z_137))))
                (merge P 138 139 140
                  (one P 138 (by exact (show word17zVector 138 = word17zData138 by decide +kernel).trans (by exact bind17_z_138)))
                  (one P 139 (by exact (show word17zVector 139 = word17zData139 by decide +kernel).trans (by exact bind17_z_139))))))
            (merge P 140 144 148
              (merge P 140 142 144
                (merge P 140 141 142
                  (one P 140 (by exact (show word17zVector 140 = word17zData140 by decide +kernel).trans (by exact bind17_z_140)))
                  (one P 141 (by exact (show word17zVector 141 = word17zData141 by decide +kernel).trans (by exact bind17_z_141))))
                (merge P 142 143 144
                  (one P 142 (by exact (show word17zVector 142 = word17zData142 by decide +kernel).trans (by exact bind17_z_142)))
                  (one P 143 (by exact (show word17zVector 143 = word17zData143 by decide +kernel).trans (by exact bind17_z_143)))))
              (merge P 144 146 148
                (merge P 144 145 146
                  (one P 144 (by exact (show word17zVector 144 = word17zData144 by decide +kernel).trans (by exact bind17_z_144)))
                  (one P 145 (by exact (show word17zVector 145 = word17zData145 by decide +kernel).trans (by exact bind17_z_145))))
                (merge P 146 147 148
                  (one P 146 (by exact (show word17zVector 146 = word17zData146 by decide +kernel).trans (by exact bind17_z_146)))
                  (one P 147 (by exact (show word17zVector 147 = word17zData147 by decide +kernel).trans (by exact bind17_z_147))))))))
        (merge P 148 163 178
          (merge P 148 155 163
            (merge P 148 151 155
              (merge P 148 149 151
                (one P 148 (by exact (show word17zVector 148 = word17zData148 by decide +kernel).trans (by exact bind17_z_148)))
                (merge P 149 150 151
                  (one P 149 (by exact (show word17zVector 149 = word17zData149 by decide +kernel).trans (by exact bind17_z_149)))
                  (one P 150 (by exact (show word17zVector 150 = word17zData150 by decide +kernel).trans (by exact bind17_z_150)))))
              (merge P 151 153 155
                (merge P 151 152 153
                  (one P 151 (by exact (show word17zVector 151 = word17zData151 by decide +kernel).trans (by exact bind17_z_151)))
                  (one P 152 (by exact (show word17zVector 152 = word17zData152 by decide +kernel).trans (by exact bind17_z_152))))
                (merge P 153 154 155
                  (one P 153 (by exact (show word17zVector 153 = word17zData153 by decide +kernel).trans (by exact bind17_z_153)))
                  (one P 154 (by exact (show word17zVector 154 = word17zData154 by decide +kernel).trans (by exact bind17_z_154))))))
            (merge P 155 159 163
              (merge P 155 157 159
                (merge P 155 156 157
                  (one P 155 (by exact (show word17zVector 155 = word17zData155 by decide +kernel).trans (by exact bind17_z_155)))
                  (one P 156 (by exact (show word17zVector 156 = word17zData156 by decide +kernel).trans (by exact bind17_z_156))))
                (merge P 157 158 159
                  (one P 157 (by exact (show word17zVector 157 = word17zData157 by decide +kernel).trans (by exact bind17_z_157)))
                  (one P 158 (by exact (show word17zVector 158 = word17zData158 by decide +kernel).trans (by exact bind17_z_158)))))
              (merge P 159 161 163
                (merge P 159 160 161
                  (one P 159 (by exact (show word17zVector 159 = word17zData159 by decide +kernel).trans (by exact bind17_z_159)))
                  (one P 160 (by exact (show word17zVector 160 = word17zData160 by decide +kernel).trans (by exact bind17_z_160))))
                (merge P 161 162 163
                  (one P 161 (by exact (show word17zVector 161 = word17zData161 by decide +kernel).trans (by exact bind17_z_161)))
                  (one P 162 (by exact (show word17zVector 162 = word17zData162 by decide +kernel).trans (by exact bind17_z_162)))))))
          (merge P 163 170 178
            (merge P 163 166 170
              (merge P 163 164 166
                (one P 163 (by exact (show word17zVector 163 = word17zData163 by decide +kernel).trans (by exact bind17_z_163)))
                (merge P 164 165 166
                  (one P 164 (by exact (show word17zVector 164 = word17zData164 by decide +kernel).trans (by exact bind17_z_164)))
                  (one P 165 (by exact (show word17zVector 165 = word17zData165 by decide +kernel).trans (by exact bind17_z_165)))))
              (merge P 166 168 170
                (merge P 166 167 168
                  (one P 166 (by exact (show word17zVector 166 = word17zData166 by decide +kernel).trans (by exact bind17_z_166)))
                  (one P 167 (by exact (show word17zVector 167 = word17zData167 by decide +kernel).trans (by exact bind17_z_167))))
                (merge P 168 169 170
                  (one P 168 (by exact (show word17zVector 168 = word17zData168 by decide +kernel).trans (by exact bind17_z_168)))
                  (one P 169 (by exact (show word17zVector 169 = word17zData169 by decide +kernel).trans (by exact bind17_z_169))))))
            (merge P 170 174 178
              (merge P 170 172 174
                (merge P 170 171 172
                  (one P 170 (by exact (show word17zVector 170 = word17zData170 by decide +kernel).trans (by exact bind17_z_170)))
                  (one P 171 (by exact (show word17zVector 171 = word17zData171 by decide +kernel).trans (by exact bind17_z_171))))
                (merge P 172 173 174
                  (one P 172 (by exact (show word17zVector 172 = word17zData172 by decide +kernel).trans (by exact bind17_z_172)))
                  (one P 173 (by exact (show word17zVector 173 = word17zData173 by decide +kernel).trans (by exact bind17_z_173)))))
              (merge P 174 176 178
                (merge P 174 175 176
                  (one P 174 (by exact (show word17zVector 174 = word17zData174 by decide +kernel).trans (by exact bind17_z_174)))
                  (one P 175 (by exact (show word17zVector 175 = word17zData175 by decide +kernel).trans (by exact bind17_z_175))))
                (merge P 176 177 178
                  (one P 176 (by exact (show word17zVector 176 = word17zData176 by decide +kernel).trans (by exact bind17_z_176)))
                  (one P 177 (by exact (show word17zVector 177 = word17zData177 by decide +kernel).trans (by exact bind17_z_177)))))))))
      (merge P 178 208 238
        (merge P 178 193 208
          (merge P 178 185 193
            (merge P 178 181 185
              (merge P 178 179 181
                (one P 178 (by exact (show word17zVector 178 = word17zData178 by decide +kernel).trans (by exact bind17_z_178)))
                (merge P 179 180 181
                  (one P 179 (by exact (show word17zVector 179 = word17zData179 by decide +kernel).trans (by exact bind17_z_179)))
                  (one P 180 (by exact (show word17zVector 180 = word17zData180 by decide +kernel).trans (by exact bind17_z_180)))))
              (merge P 181 183 185
                (merge P 181 182 183
                  (one P 181 (by exact (show word17zVector 181 = word17zData181 by decide +kernel).trans (by exact bind17_z_181)))
                  (one P 182 (by exact (show word17zVector 182 = word17zData182 by decide +kernel).trans (by exact bind17_z_182))))
                (merge P 183 184 185
                  (one P 183 (by exact (show word17zVector 183 = word17zData183 by decide +kernel).trans (by exact bind17_z_183)))
                  (one P 184 (by exact (show word17zVector 184 = word17zData184 by decide +kernel).trans (by exact bind17_z_184))))))
            (merge P 185 189 193
              (merge P 185 187 189
                (merge P 185 186 187
                  (one P 185 (by exact (show word17zVector 185 = word17zData185 by decide +kernel).trans (by exact bind17_z_185)))
                  (one P 186 (by exact (show word17zVector 186 = word17zData186 by decide +kernel).trans (by exact bind17_z_186))))
                (merge P 187 188 189
                  (one P 187 (by exact (show word17zVector 187 = word17zData187 by decide +kernel).trans (by exact bind17_z_187)))
                  (one P 188 (by exact (show word17zVector 188 = word17zData188 by decide +kernel).trans (by exact bind17_z_188)))))
              (merge P 189 191 193
                (merge P 189 190 191
                  (one P 189 (by exact (show word17zVector 189 = word17zData189 by decide +kernel).trans (by exact bind17_z_189)))
                  (one P 190 (by exact (show word17zVector 190 = word17zData190 by decide +kernel).trans (by exact bind17_z_190))))
                (merge P 191 192 193
                  (one P 191 (by exact (show word17zVector 191 = word17zData191 by decide +kernel).trans (by exact bind17_z_191)))
                  (one P 192 (by exact (show word17zVector 192 = word17zData192 by decide +kernel).trans (by exact bind17_z_192)))))))
          (merge P 193 200 208
            (merge P 193 196 200
              (merge P 193 194 196
                (one P 193 (by exact (show word17zVector 193 = word17zData193 by decide +kernel).trans (by exact bind17_z_193)))
                (merge P 194 195 196
                  (one P 194 (by exact (show word17zVector 194 = word17zData194 by decide +kernel).trans (by exact bind17_z_194)))
                  (one P 195 (by exact (show word17zVector 195 = word17zData195 by decide +kernel).trans (by exact bind17_z_195)))))
              (merge P 196 198 200
                (merge P 196 197 198
                  (one P 196 (by exact (show word17zVector 196 = word17zData196 by decide +kernel).trans (by exact bind17_z_196)))
                  (one P 197 (by exact (show word17zVector 197 = word17zData197 by decide +kernel).trans (by exact bind17_z_197))))
                (merge P 198 199 200
                  (one P 198 (by exact (show word17zVector 198 = word17zData198 by decide +kernel).trans (by exact bind17_z_198)))
                  (one P 199 (by exact (show word17zVector 199 = word17zData199 by decide +kernel).trans (by exact bind17_z_199))))))
            (merge P 200 204 208
              (merge P 200 202 204
                (merge P 200 201 202
                  (one P 200 (by exact (show word17zVector 200 = word17zData200 by decide +kernel).trans (by exact bind17_z_200)))
                  (one P 201 (by exact (show word17zVector 201 = word17zData201 by decide +kernel).trans (by exact bind17_z_201))))
                (merge P 202 203 204
                  (one P 202 (by exact (show word17zVector 202 = word17zData202 by decide +kernel).trans (by exact bind17_z_202)))
                  (one P 203 (by exact (show word17zVector 203 = word17zData203 by decide +kernel).trans (by exact bind17_z_203)))))
              (merge P 204 206 208
                (merge P 204 205 206
                  (one P 204 (by exact (show word17zVector 204 = word17zData204 by decide +kernel).trans (by exact bind17_z_204)))
                  (one P 205 (by exact (show word17zVector 205 = word17zData205 by decide +kernel).trans (by exact bind17_z_205))))
                (merge P 206 207 208
                  (one P 206 (by exact (show word17zVector 206 = word17zData206 by decide +kernel).trans (by exact bind17_z_206)))
                  (one P 207 (by exact (show word17zVector 207 = word17zData207 by decide +kernel).trans (by exact bind17_z_207))))))))
        (merge P 208 223 238
          (merge P 208 215 223
            (merge P 208 211 215
              (merge P 208 209 211
                (one P 208 (by exact (show word17zVector 208 = word17zData208 by decide +kernel).trans (by exact bind17_z_208)))
                (merge P 209 210 211
                  (one P 209 (by exact (show word17zVector 209 = word17zData209 by decide +kernel).trans (by exact bind17_z_209)))
                  (one P 210 (by exact (show word17zVector 210 = word17zData210 by decide +kernel).trans (by exact bind17_z_210)))))
              (merge P 211 213 215
                (merge P 211 212 213
                  (one P 211 (by exact (show word17zVector 211 = word17zData211 by decide +kernel).trans (by exact bind17_z_211)))
                  (one P 212 (by exact (show word17zVector 212 = word17zData212 by decide +kernel).trans (by exact bind17_z_212))))
                (merge P 213 214 215
                  (one P 213 (by exact (show word17zVector 213 = word17zData213 by decide +kernel).trans (by exact bind17_z_213)))
                  (one P 214 (by exact (show word17zVector 214 = word17zData214 by decide +kernel).trans (by exact bind17_z_214))))))
            (merge P 215 219 223
              (merge P 215 217 219
                (merge P 215 216 217
                  (one P 215 (by exact (show word17zVector 215 = word17zData215 by decide +kernel).trans (by exact bind17_z_215)))
                  (one P 216 (by exact (show word17zVector 216 = word17zData216 by decide +kernel).trans (by exact bind17_z_216))))
                (merge P 217 218 219
                  (one P 217 (by exact (show word17zVector 217 = word17zData217 by decide +kernel).trans (by exact bind17_z_217)))
                  (one P 218 (by exact (show word17zVector 218 = word17zData218 by decide +kernel).trans (by exact bind17_z_218)))))
              (merge P 219 221 223
                (merge P 219 220 221
                  (one P 219 (by exact (show word17zVector 219 = word17zData219 by decide +kernel).trans (by exact bind17_z_219)))
                  (one P 220 (by exact (show word17zVector 220 = word17zData220 by decide +kernel).trans (by exact bind17_z_220))))
                (merge P 221 222 223
                  (one P 221 (by exact (show word17zVector 221 = word17zData221 by decide +kernel).trans (by exact bind17_z_221)))
                  (one P 222 (by exact (show word17zVector 222 = word17zData222 by decide +kernel).trans (by exact bind17_z_222)))))))
          (merge P 223 230 238
            (merge P 223 226 230
              (merge P 223 224 226
                (one P 223 (by exact (show word17zVector 223 = word17zData223 by decide +kernel).trans (by exact bind17_z_223)))
                (merge P 224 225 226
                  (one P 224 (by exact (show word17zVector 224 = word17zData224 by decide +kernel).trans (by exact bind17_z_224)))
                  (one P 225 (by exact (show word17zVector 225 = word17zData225 by decide +kernel).trans (by exact bind17_z_225)))))
              (merge P 226 228 230
                (merge P 226 227 228
                  (one P 226 (by exact (show word17zVector 226 = word17zData226 by decide +kernel).trans (by exact bind17_z_226)))
                  (one P 227 (by exact (show word17zVector 227 = word17zData227 by decide +kernel).trans (by exact bind17_z_227))))
                (merge P 228 229 230
                  (one P 228 (by exact (show word17zVector 228 = word17zData228 by decide +kernel).trans (by exact bind17_z_228)))
                  (one P 229 (by exact (show word17zVector 229 = word17zData229 by decide +kernel).trans (by exact bind17_z_229))))))
            (merge P 230 234 238
              (merge P 230 232 234
                (merge P 230 231 232
                  (one P 230 (by exact (show word17zVector 230 = word17zData230 by decide +kernel).trans (by exact bind17_z_230)))
                  (one P 231 (by exact (show word17zVector 231 = word17zData231 by decide +kernel).trans (by exact bind17_z_231))))
                (merge P 232 233 234
                  (one P 232 (by exact (show word17zVector 232 = word17zData232 by decide +kernel).trans (by exact bind17_z_232)))
                  (one P 233 (by exact (show word17zVector 233 = word17zData233 by decide +kernel).trans (by exact bind17_z_233)))))
              (merge P 234 236 238
                (merge P 234 235 236
                  (one P 234 (by exact (show word17zVector 234 = word17zData234 by decide +kernel).trans (by exact bind17_z_234)))
                  (one P 235 (by exact (show word17zVector 235 = word17zData235 by decide +kernel).trans (by exact bind17_z_235))))
                (merge P 236 237 238
                  (one P 236 (by exact (show word17zVector 236 = word17zData236 by decide +kernel).trans (by exact bind17_z_236)))
                  (one P 237 (by exact (show word17zVector 237 = word17zData237 by decide +kernel).trans (by exact bind17_z_237))))))))))

end Selection
